import Langlands.Cohomology.OpenRestrictionCohomology
import Mathlib.Topology.FiberBundle.IsHomeomorphicTrivialBundle

/-!
# Direct images along locally trivial maps with locally constant coefficients

Let `π : T → B` be a continuous map that is locally a product projection `V × F → V`, over a
base with a basis of contractible open sets. The cohomology sheaves of `Rπ_*` of a sheaf of
locally constant functions on `T` are then locally constant on `B`, with sections over a
contractible trivializing open equal to the cohomology of the model fibre `F`. The main result
`directImage_rows` records the consequence used for elementary fibrations: when the fibre
cohomology vanishes above degree one and is finite in degrees zero and one, the higher direct
images vanish above degree one and are finite locally constant in degrees zero and one.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Topology Set

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Cohomology.LocallyTrivialDirectImage

open Langlands.Sheaf Langlands.Cohomology.TopologicalDerivedSections
  Langlands.Cohomology.HomologyPresheaf Langlands.Cohomology.OpenRestriction
  Langlands.Cohomology.LocallyConstantCohomology

variable {T B : TopCat.{u}} (π : T ⟶ B)

section Trivialization

variable {π} {V : Set B} {F : Type u} [TopologicalSpace F] (e : π ⁻¹' V ≃ₜ V × F)
  (he : ∀ x, (e x).1 = V.restrictPreimage π x)

include he in
/-- A trivialization over `V` lies over `V`: its inverse lands in the fibre over the first
coordinate. -/
theorem proj_symm (z : V × F) : π (e.symm z).1 = z.1.1 := by
  have h := he (e.symm z)
  rw [e.apply_symm_apply] at h
  exact (congrArg Subtype.val h).symm

include he in
/-- A trivialization over `V` has first coordinate the restriction of `π`. -/
theorem apply_eq (x : π ⁻¹' V) : e x = (V.restrictPreimage π x, (e x).2) :=
  Prod.ext (he x) rfl

/-- A trivialization over `V` identifies the fibre over a point of `V` with the model fibre. -/
def fibreHomeomorph {b : B} (hb : b ∈ V) : F ≃ₜ π ⁻¹' {b} where
  toFun y := ⟨(e.symm (⟨b, hb⟩, y)).1, by
    simp only [mem_preimage, mem_singleton_iff]
    exact proj_symm e he _⟩
  invFun x := (e ⟨x.1, by
    simp only [mem_preimage]
    rw [show π x.1 = b from x.2]
    exact hb⟩).2
  left_inv y := by simp
  right_inv x := by
    apply Subtype.ext
    have hx : π x.1 = b := x.2
    have hmem : x.1 ∈ π ⁻¹' V := by simp only [mem_preimage]; rw [hx]; exact hb
    have h := apply_eq e he ⟨x.1, hmem⟩
    have h' : V.restrictPreimage π ⟨x.1, hmem⟩ = ⟨b, hb⟩ := Subtype.ext hx
    rw [h'] at h
    simp only
    rw [← h, e.symm_apply_apply]
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp (e.symm.continuous.comp (by fun_prop))
  continuous_invFun := by
    apply continuous_snd.comp
    apply e.continuous.comp
    exact continuous_subtype_val.subtype_mk _

variable (W : Opens B) (hW : (W : Set B) ⊆ V)

/-- Over an open `W ⊆ V`, the trivialization identifies the preimage of `W` with `W × F`. -/
def restrictHomeomorph : space ((Opens.map π).obj W) ≃ₜ W × F where
  toFun x := (⟨π x.1, x.2⟩, (e ⟨x.1, hW x.2⟩).2)
  invFun z := ⟨(e.symm (⟨z.1.1, hW z.1.2⟩, z.2)).1, by
    change π _ ∈ W
    rw [proj_symm e he]
    exact z.1.2⟩
  left_inv x := by
    apply Subtype.ext
    have h := apply_eq e he ⟨x.1, hW x.2⟩
    simp only
    rw [show ((⟨π x.1, hW x.2⟩ : V), (e ⟨x.1, hW x.2⟩).2) = e ⟨x.1, hW x.2⟩ from h.symm,
      e.symm_apply_apply]
  right_inv z := by
    apply Prod.ext
    · apply Subtype.ext
      exact proj_symm e he _
    · simp
  continuous_toFun := by
    apply Continuous.prodMk
    · exact (π.hom.continuous.comp continuous_subtype_val).subtype_mk _
    · exact continuous_snd.comp (e.continuous.comp (continuous_subtype_val.subtype_mk _))
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_subtype_val.comp
    apply e.symm.continuous.comp
    exact ((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk continuous_snd

/-- The projection of the preimage of `W ⊆ V` to the model fibre. -/
def fibreProjection : space ((Opens.map π).obj W) ⟶ TopCat.of F :=
  TopCat.ofHom ⟨fun x => (e ⟨x.1, hW x.2⟩).2,
    continuous_snd.comp (e.continuous.comp (continuous_subtype_val.subtype_mk _))⟩

/-- The projection to the model fibre is the trivialization over `W` followed by the second
projection of `W × F`. -/
theorem fibreProjection_eq :
    fibreProjection e W hW =
      (TopCat.isoOfHomeo (restrictHomeomorph e he W hW)).hom ≫ prodSnd W F :=
  rfl

/-- The projections to the model fibre are compatible with the inclusions of preimages. -/
theorem inclusion_comp_fibreProjection {W' : Opens B} (i : W' ⟶ W) :
    inclusion ((Opens.map π).map i) ≫ fibreProjection e W hW =
      fibreProjection e W' (fun _ hx => hW (leOfHom i hx)) :=
  rfl

variable (R : Type u) [CommRing R] (M : Type u) [AddCommGroup M] [Module R M]

include he in
/-- Over a contractible open `W ⊆ V`, pullback along the projection to the model fibre is an
isomorphism on cohomology with locally constant coefficients. -/
theorem isIso_lcPullback_fibreProjection [ContractibleSpace W] (q : ℕ) :
    IsIso (lcPullback R M (fibreProjection e W hW) q) := by
  rw [fibreProjection_eq e he, ← lcPullback_comp]
  have := isIso_lcPullback_prodSnd R M W F q
  have := isIso_lcPullback_of_isIso R M (TopCat.isoOfHomeo (X := space ((Opens.map π).obj W))
    (Y := TopCat.of (W × F)) (restrictHomeomorph e he W hW)).hom q
  infer_instance

include e he hW in
/-- For contractible opens `W' ≤ W ⊆ V`, restriction from the preimage of `W` to the preimage
of `W'` is an isomorphism on cohomology with locally constant coefficients. -/
theorem isIso_lcPullback_inclusion {W' : Opens B} (i : W' ⟶ W) [ContractibleSpace W]
    [ContractibleSpace W'] (q : ℕ) :
    IsIso (lcPullback R M (inclusion ((Opens.map π).map i)) q) := by
  have h₁ := isIso_lcPullback_fibreProjection e he W hW R M q
  have h₂ := isIso_lcPullback_fibreProjection e he W' (fun _ hx => hW (leOfHom i hx)) R M q
  rw [← inclusion_comp_fibreProjection e W hW i, ← lcPullback_comp] at h₂
  exact IsIso.of_isIso_comp_left (lcPullback R M (fibreProjection e W hW) q) _

end Trivialization

section DirectImage

variable (R : Type u) [CommRing R] {M : Type u} [AddCommGroup M] [Module R M]
  {G : ModuleSheaf T R} (eG : G ≅ LocallyConstantFunctions.sheaf T R M) (I : InjectiveResolution G)

/-- The direct image of an injective resolution. -/
abbrev directImageComplex : CochainComplex (ModuleSheaf B R) ℕ :=
  ((TopCat.Sheaf.pushforward (ModuleCat.{u} R) π).mapHomologicalComplex _).obj I.cocomplex

/-- The value on `W` of the cohomology presheaf of the direct image is the cohomology of the
preimage of `W` with locally constant coefficients. -/
def presheafIso (q : ℕ) (W : Opens B) :
    (homologyPresheaf R (directImageComplex π R I) q).obj (op W) ≅
      lcCohomology R M (space ((Opens.map π).obj W)) q :=
  homologyPresheafObjIso R (directImageComplex π R I) q W ≪≫
    lcSectionsCohomologyIso R I eG ((Opens.map π).obj W) q

/-- The restriction maps of the cohomology presheaf of the direct image are pullbacks along the
inclusions of preimages. -/
theorem presheafIso_naturality (q : ℕ) {W W' : Opens B} (i : W' ⟶ W) :
    (homologyPresheaf R (directImageComplex π R I) q).map i.op ≫
        (presheafIso π R eG I q W').hom =
      (presheafIso π R eG I q W).hom ≫
        lcPullback R M (inclusion ((Opens.map π).map i)) q := by
  simp only [presheafIso, Iso.trans_hom]
  rw [← Category.assoc, homologyPresheafObjIso_naturality, Category.assoc, Category.assoc]
  congr 1
  exact lcSectionsCohomologyIso_naturality R I eG ((Opens.map π).map i) q

end DirectImage

section Rows

variable (R : Type u) [CommRing R] {M : Type u} [AddCommGroup M] [Module R M]
  {G : ModuleSheaf T R} (eG : G ≅ LocallyConstantFunctions.sheaf T R M) (I : InjectiveResolution G)

local notation "P" => homologyPresheaf R (directImageComplex π R I)

variable {π} {V : Set B} {F : Type u} [TopologicalSpace F] (e : π ⁻¹' V ≃ₜ V × F)
  (he : ∀ x, (e x).1 = V.restrictPreimage π x)

include eG e he in
/-- Restriction of the cohomology presheaf of the direct image between contractible opens
inside a trivializing open is bijective. -/
theorem bijective_map_of_contractible (W : Opens B) (hW : (W : Set B) ⊆ V) [ContractibleSpace W]
    {W' : Opens B} (i : W' ⟶ W) [ContractibleSpace W'] (q : ℕ) :
    Function.Bijective ((P q).map i.op) := by
  have h := presheafIso_naturality π R eG I q i
  have := isIso_lcPullback_inclusion e he W hW R M i q
  have hP : (P q).map i.op = ((presheafIso π R eG I q W).hom ≫
      lcPullback R M (inclusion ((Opens.map π).map i)) q) ≫ (presheafIso π R eG I q W').inv :=
    (Iso.eq_comp_inv _).mpr h
  have : IsIso ((P q).map i.op) := by rw [hP]; infer_instance
  exact ConcreteCategory.bijective_of_isIso _

include eG e he in
/-- A point of a trivializing open `V` has an open neighbourhood `W ⊆ V` on which every germ
map of the cohomology presheaf of the direct image is bijective and whose sections are the
cohomology of the model fibre. -/
theorem exists_good_neighbourhood
    (hbasis : ∀ (b : B) (W : Set B), W ∈ 𝓝 b →
      ∃ N : Set B, IsOpen N ∧ b ∈ N ∧ N ⊆ W ∧ ContractibleSpace N)
    (hV : IsOpen V) {t : B} (ht : t ∈ V) :
    ∃ W : Opens B, t ∈ W ∧
      (∀ q y (hy : y ∈ W), Function.Bijective ((P q).germ W y hy)) ∧
      ∀ q, Nonempty ((P q).obj (op W) ≅ lcCohomology R M (TopCat.of F) q) := by
  obtain ⟨N, hNo, htN, hNV, hNc⟩ := hbasis t V (hV.mem_nhds ht)
  let W : Opens B := ⟨N, hNo⟩
  have : ContractibleSpace W := hNc
  refine ⟨W, htN, fun q y hy => ?_, fun q => ?_⟩
  · refine bijective_germ_of_bijective_map (P q) (fun y hy U hyU => ?_) y hy
    obtain ⟨N', hN'o, hyN', hN'sub, hN'c⟩ :=
      hbasis y (U ∩ W) (Filter.inter_mem (U.isOpen.mem_nhds hyU) (W.isOpen.mem_nhds hy))
    let W' : Opens B := ⟨N', hN'o⟩
    have : ContractibleSpace W' := hN'c
    exact ⟨W', homOfLE (fun x hx => (hN'sub hx).2), hyN', fun x hx => (hN'sub hx).1,
      bijective_map_of_contractible R eG I e he W hNV _ q⟩
  · have := isIso_lcPullback_fibreProjection e he W hNV R M q
    exact ⟨presheafIso π R eG I q W ≪≫ (asIso (lcPullback R M (fibreProjection e W hNV) q)).symm⟩

include eG in
variable (π) in
/-- If the base has a basis of contractible open sets and the map is locally a product with
fibres whose cohomology with locally constant coefficients vanishes above degree one and is
finite in degrees zero and one, then the direct image of an injective resolution of the sheaf of
locally constant functions has vanishing cohomology sheaves above degree one and finite locally
constant cohomology sheaves in degrees zero and one. -/
theorem directImage_rows
    (hbasis : ∀ (b : B) (W : Set B), W ∈ 𝓝 b →
      ∃ N : Set B, IsOpen N ∧ b ∈ N ∧ N ⊆ W ∧ ContractibleSpace N)
    (hloc : ∀ b : B, ∃ V : Set B, IsOpen V ∧ b ∈ V ∧
      ∃ (F : Type u) (_ : TopologicalSpace F),
        IsHomeomorphicTrivialFiberBundle F (V.restrictPreimage π) ∧
          (∀ i, IsZero (lcCohomology R M (TopCat.of F) (i + 2))) ∧
          Finite (lcCohomology R M (TopCat.of F) 0) ∧ Finite (lcCohomology R M (TopCat.of F) 1)) :
    (∀ i, IsZero ((directImageComplex π R I).homology (i + 2))) ∧
      TopCat.Sheaf.IsFiniteLocallyConstant ((directImageComplex π R I).homology 0) ∧
      TopCat.Sheaf.IsFiniteLocallyConstant ((directImageComplex π R I).homology 1) := by
  have key : ∀ t : B, ∃ W : Opens B, t ∈ W ∧
      (∀ q y (hy : y ∈ W), Function.Bijective ((P q).germ W y hy)) ∧
      (∀ i, IsZero ((P (i + 2)).obj (op W))) ∧ Finite ((P 0).obj (op W)) ∧
      Finite ((P 1).obj (op W)) := by
    intro t
    obtain ⟨V, hV, ht, F, _, ⟨e, he⟩, hz, h0, h1⟩ := hloc t
    obtain ⟨W, htW, hgerm, hiso⟩ := exists_good_neighbourhood R eG I e he hbasis hV ht
    exact ⟨W, htW, hgerm, fun i => (hz i).of_iso (hiso (i + 2)).some,
      Finite.of_equiv _ (hiso 0).some.toLinearEquiv.toEquiv.symm,
      Finite.of_equiv _ (hiso 1).some.toLinearEquiv.toEquiv.symm⟩
  refine ⟨fun i => ?_, ?_, ?_⟩
  · refine IsZero.of_iso ?_ (sheafifyHomologyPresheafIso R (directImageComplex π R I) (i + 2)).symm
    refine isZero_presheafToSheaf _ (fun t => ?_)
    obtain ⟨W, htW, hgerm, hz, -, -⟩ := key t
    exact ⟨W, htW, hz i, hgerm _ t htW⟩
  · refine TopCat.Sheaf.IsFiniteLocallyConstant.of_iso
      (sheafifyHomologyPresheafIso R (directImageComplex π R I) 0) ?_
    refine isFiniteLocallyConstant_presheafToSheaf _ (fun t => ?_)
    obtain ⟨W, htW, hgerm, -, h0, -⟩ := key t
    exact ⟨W, htW, h0, hgerm 0⟩
  · refine TopCat.Sheaf.IsFiniteLocallyConstant.of_iso
      (sheafifyHomologyPresheafIso R (directImageComplex π R I) 1) ?_
    refine isFiniteLocallyConstant_presheafToSheaf _ (fun t => ?_)
    obtain ⟨W, htW, hgerm, -, -, h1⟩ := key t
    exact ⟨W, htW, h1, hgerm 1⟩

end Rows

end Langlands.Cohomology.LocallyTrivialDirectImage

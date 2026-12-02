import Langlands.Geometry.Building.Admissible.AdaptedEmbeddingProof
import Langlands.Geometry.Building.Admissible.IsomorphismProof
import Langlands.Geometry.Building.Admissible.Maps
import Langlands.Geometry.Building.ApartmentFixedPointReduction
import Langlands.Geometry.Building.CentralIsogenyTranslation
import Langlands.BruhatTits.Cartan.CentralizerRealComparison
import Langlands.Geometry.Building.FullValidity.AffineApartment
import Langlands.GroupScheme.Rational.CharacterRestrictionProof
import Langlands.GroupScheme.Rational.CentralTorusFixedness
import Langlands.GroupScheme.Absolute.SolvableMaximalTorusSemidirectOfSection
import Langlands.GroupScheme.SimplyConnected.DerivedCoverSplitTorusAssembly

/-! # Central coordinates in admissible apartment maps -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace Langlands.Plancherel
open Langlands.BruhatTits

namespace Langlands.Geometry.Building.ValuationBuildingData

variable {F : Type u} [Field F] {G H : GroupScheme (Spec (CommRingCat.of F))}

private theorem characterRestriction_comp_torus
    {S T : CommGroupScheme (Spec (CommRingCat.of F))}
    (t : S ⟶ T) (j : T.toGrp ⟶ H) (χ : rationalCharacters H) :
    Cartan.characterRestriction (CommGroupScheme.groupHom t ≫ j) χ =
      t ≫ Cartan.characterRestriction j χ := by
  rw [Cartan.characterRestriction, AddMonoidHom.comp_apply, characterRestrict_comp,
    AddMonoidHom.comp_apply]
  rfl

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

private theorem centralFactor_smul_add (g : rationalPoints G) (v w : CentralFactor G) :
    g • (v + w) = v + g • w := by
  rw [CentralFactor.smul_eq, CentralFactor.smul_eq, add_sub_assoc]

variable [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
variable {B : ValuationBuildingData G} {C : ValuationBuildingData H}

/-- An admissible reduced map lifts to the enlarged products using the map of central factors. -/
theorem IsAdmissibleMap.enlarged {f : G ⟶ H}
    {Φ : B.ReducedBuilding → C.ReducedBuilding} (hΦ : IsAdmissibleMap B C f Φ) :
    IsAdmissibleEnlargedMap B C f (fun z => (Φ z.1, centralFactorMap f z.2)) where
  map_smul g z := Prod.ext (hΦ.map_smul g z.1) (centralFactorMap_smul f g z.2)
  apartment g := by
    obtain ⟨h, t, ht, a, ha, hv⟩ := hΦ.apartment g
    let b := fun v : CentralFactor G => h⁻¹ • (rationalPoints.map f g • centralFactorMap f v)
    refine ⟨h, t, ht, fun x => (a x.1, b x.2), ?_, ?_⟩
    · intro x
      refine Prod.ext (ha x.1) ?_
      change centralFactorMap f (g • x.2) = h • b x.2
      dsimp only [b]
      rw [centralFactorMap_smul, smul_inv_smul]
    · intro v x
      apply Prod.ext
      · exact hv v x.1
      · change b ((B.enlargedTranslation v).2 + x.2) =
          (C.enlargedTranslation (cocharacterMapReal t v)).2 + b x.2
        dsimp only [b]
        rw [map_add, centralFactor_smul_add, centralFactor_smul_add,
          ht.enlargedTranslation_snd]

section Splitting

variable {T : B.ApartmentSplitting} (hB : B.SatisfiesAffineApartmentAxiom T)
include hB

/-- Cocharacters of the derived torus translate in the reduced apartment alone. -/
theorem enlargedTranslation_snd_derived (v : V T.derivedTorus) :
    (B.enlargedTranslation (cocharacterMapReal T.e v)).2 = 0 := by
  apply (CentralFactor.dualEquiv G).injective
  apply AddMonoidHom.ext
  intro χ
  change CentralFactor.dualEquiv G (B.enlargedTranslation (cocharacterMapReal T.e v)).2 χ = 0
  rw [ValuationBuildingData.enlargedTranslation_snd, eval_cocharacterMapReal,
    ← characterRestriction_comp_torus, ← hB.j_comp_d, Cartan.characterRestriction,
    AddMonoidHom.comp_apply, characterRestrict_comp, AddMonoidHom.comp_apply,
    hB.isDerivedSubgroup.characterRestrict_eq_zero, map_zero, map_zero, eval_zero_char]

/-- Cocharacters of the split component translate the entire central factor. -/
theorem enlargedTranslation_snd_central_bijective :
    Function.Bijective (fun w : V T.centralTorus =>
      (B.enlargedTranslation (cocharacterMapReal T.a w)).2) := by
  let a := CommGroupScheme.groupHom T.a ≫ B.i
  obtain ⟨hi, hindex⟩ := characterRestriction F G B.isConnectedReductive T.centralTorus a
    hB.isSplitComponent
  let := hindex
  have h := Cartan.restrictionEvaluation_bijective
    hB.isSplitComponent.isCentralSplitTorus.isSplitSubtorus.1 a hi
  have heq : (fun w : V T.centralTorus => (B.enlargedTranslation (cocharacterMapReal T.a w)).2) =
      fun w => (CentralFactor.dualEquiv G).symm (Cartan.restrictionEvaluation a w) := by
    funext w
    apply (CentralFactor.dualEquiv G).injective
    apply AddMonoidHom.ext
    intro χ
    rw [ValuationBuildingData.enlargedTranslation_snd, LinearEquiv.apply_symm_apply,
      Cartan.restrictionEvaluation_apply, eval_cocharacterMapReal, characterRestriction_comp_torus]
  rw [heq]
  exact (CentralFactor.dualEquiv G).symm.bijective.comp h

/-- The split component maps to zero in the reduced translation space. -/
theorem enlargedTranslation_fst_central (w : V T.centralTorus) :
    (B.enlargedTranslation (cocharacterMapReal T.a w)).1 = 0 := by
  rw [ValuationBuildingData.enlargedTranslation_fst, Submodule.Quotient.mk_eq_zero,
    ← hB.range_cocharacterMapReal_a]
  exact LinearMap.mem_range_self _ _

end Splitting

/-- Precomposition by a central translation preserves enlarged admissibility. -/
theorem IsAdmissibleEnlargedMap.comp_centralTranslate
    {f : G ⟶ H} {θ : B.EnlargedBuilding → C.EnlargedBuilding}
    (hθ : IsAdmissibleEnlargedMap B C f θ) (c : CentralFactor G) :
    IsAdmissibleEnlargedMap B C f (fun z => θ (B.centralTranslate c z)) where
  map_smul g z := by rw [B.centralTranslate_smul, hθ.map_smul]
  apartment g := by
    obtain ⟨h, t, ht, a, ha, hv⟩ := hθ.apartment g
    let b := fun x : B.EnlargedApartment => (x.1, x.2 + c)
    refine ⟨h, t, ht, a ∘ b, ?_, ?_⟩
    · intro x
      have he : B.centralTranslate c (B.enlargedTranslatedApartmentMap g x) =
          B.enlargedTranslatedApartmentMap g (b x) := by
        exact B.centralTranslate_smul c g (B.enlargedApartmentMap x)
      rw [he]
      exact ha _
    · intro v x
      have he : b (B.enlargedTranslation v +ᵥ x) = B.enlargedTranslation v +ᵥ b x :=
        Prod.ext rfl (add_assoc _ _ _)
      change a (b (B.enlargedTranslation v +ᵥ x)) =
        C.enlargedTranslation (cocharacterMapReal t v) +ᵥ a (b x)
      rw [he, hv]

section ProductForm

variable {T : B.ApartmentSplitting} (hB : B.SatisfiesAffineApartmentAxiom T)
variable {f : G ⟶ H} {θ : B.EnlargedBuilding → C.EnlargedBuilding}

private theorem enlargedTranslatedApartmentMap_vadd_snd
    (g : rationalPoints G) (v : V B.S) (x : B.EnlargedApartment) :
    (B.enlargedTranslatedApartmentMap g (B.enlargedTranslation v +ᵥ x)).2 =
      (B.enlargedTranslation v).2 + (B.enlargedTranslatedApartmentMap g x).2 :=
  centralFactor_smul_add g _ _

private theorem enlargedTranslatedApartmentMap_pair (g : rationalPoints G)
    (x : B.Apartment) (c : CentralFactor G) :
    B.enlargedTranslatedApartmentMap g (x, g⁻¹ • c) = (B.translatedApartmentMap g x, c) :=
  Prod.ext rfl (smul_inv_smul _ _)

include hB in
/-- The central coordinate of an admissible map is a constant plus the induced linear map,
provided any two reduced points lie in a common apartment. -/
theorem IsAdmissibleEnlargedMap.central_coordinate
    (hθ : IsAdmissibleEnlargedMap B C f θ)
    (hcommon : ∀ x : B.ReducedBuilding, B.HasCommonApartmentWith x)
    (x₀ : B.ReducedBuilding) (z : B.EnlargedBuilding) :
    (θ z).2 = centralFactorMap f z.2 + (θ (x₀, 0)).2 := by
  obtain ⟨Y, ⟨g, rfl⟩, hx, hx₀⟩ := hcommon z.1 x₀
  rw [← B.range_translatedApartmentMap] at hx hx₀
  obtain ⟨x, hx⟩ := hx
  obtain ⟨x', hx'⟩ := hx₀
  obtain ⟨h, t, ht, a, ha, hv⟩ := hθ.apartment g
  let p : B.EnlargedApartment := (x', g⁻¹ • 0)
  let q : B.EnlargedApartment := (x, g⁻¹ • z.2)
  have hp : B.enlargedTranslatedApartmentMap g p = (x₀, 0) := by
    dsimp only [p]
    rw [enlargedTranslatedApartmentMap_pair, hx']
  have hq : B.enlargedTranslatedApartmentMap g q = z := by
    dsimp only [q]
    rw [enlargedTranslatedApartmentMap_pair, hx]
  obtain ⟨v, hqv⟩ := (enlargedTranslation_bijective _ hB).2 (q -ᵥ p)
  have heq : B.enlargedTranslation v +ᵥ p = q := by rw [hqv, vsub_vadd]
  have hcen : (B.enlargedTranslation v).2 = z.2 := by
    have he := enlargedTranslatedApartmentMap_vadd_snd g v p
    rwa [heq, hq, hp, add_zero, eq_comm] at he
  calc
    (θ z).2 = (θ (B.enlargedTranslatedApartmentMap g (B.enlargedTranslation v +ᵥ p))).2 :=
      congrArg (fun y => (θ y).2) (congrArg (B.enlargedTranslatedApartmentMap g) heq |>.trans hq).symm
    _ = _ := by
      rw [ha, hv, enlargedTranslatedApartmentMap_vadd_snd, ht.enlargedTranslation_snd,
        hcen, ← ha, hp]

private theorem IsChartTorusMap.enlargedTranslation_fst_central
    {g : rationalPoints G} {h : rationalPoints H} {t : B.S ⟶ C.S}
    (ht : IsChartTorusMap B C f g h t)
    (hc : IsCentral (CommGroupScheme.groupHom T.a ≫ B.i ≫ f)) (w : V T.centralTorus)
    (hA : IsCentral (CommGroupScheme.groupHom T.a ≫ B.i))
    (hS : IsSplitTorus T.centralTorus.toGrp) :
    (C.enlargedTranslation (cocharacterMapReal t (cocharacterMapReal T.a w))).1 = 0 := by
  let : Smooth H.X.hom := C.isConnectedReductive.smooth
  have hsq : CommGroupScheme.groupHom (T.a ≫ t) ≫ C.i ≫ (H.innerIso h).hom =
      CommGroupScheme.groupHom T.a ≫ B.i ≫ f := by
    change (CommGroupScheme.groupHom T.a ≫ CommGroupScheme.groupHom t) ≫ C.i ≫
      (H.innerIso h).hom = _
    rw [Category.assoc, ← ht, ← Category.assoc (CommGroupScheme.groupHom T.a) B.i,
      ← Category.assoc, hA.comp_innerIso_hom]
    exact Category.assoc _ _ _
  have hc' : IsCentral (CommGroupScheme.groupHom (T.a ≫ t) ≫ C.i) := by
    have he : CommGroupScheme.groupHom (T.a ≫ t) ≫ C.i =
        (CommGroupScheme.groupHom T.a ≫ B.i ≫ f) ≫ (H.innerIso h).inv := by
      rw [← hsq, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [he]
    rw [← innerIso_inv_hom, hc.comp_innerIso_hom]
    exact hc
  rw [ValuationBuildingData.enlargedTranslation_fst, Submodule.Quotient.mk_eq_zero,
    ← LinearMap.comp_apply, ← cocharacterMapReal_comp, mem_rootAnnihilator]
  intro χ hχ
  rw [eval_cocharacterMapReal, root_restrict_eq_zero_of_isCentral C.i (T.a ≫ t) hS hc' hχ,
    eval_zero_char]

include hB in
/-- If the source split component maps centrally, the reduced coordinate depends only on
the source reduced point and defines an admissible map of reduced buildings.
See `IsAdmissibleEnlargedMap.central_coordinate` for the affine central-coordinate formula. -/
theorem IsAdmissibleEnlargedMap.reduced
    (hθ : IsAdmissibleEnlargedMap B C f θ)
    (hc : IsCentral (CommGroupScheme.groupHom T.a ≫ B.i ≫ f))
    (hC : Function.Injective C.apartmentMap) :
    (∀ z : B.EnlargedBuilding, (θ z).1 = (θ (z.1, 0)).1) ∧
      IsAdmissibleMap B C f (fun x => (θ (x, 0)).1) := by
  have hf (g : rationalPoints G) (x : B.Apartment) (v w : CentralFactor G) :
      (θ (B.translatedApartmentMap g x, v)).1 =
        (θ (B.translatedApartmentMap g x, w)).1 := by
    obtain ⟨h, t, ht, a, ha, hv⟩ := hθ.apartment g
    let p : B.EnlargedApartment := (x, g⁻¹ • w)
    obtain ⟨u, hu⟩ := (enlargedTranslation_snd_central_bijective hB).2
      (g⁻¹ • v - g⁻¹ • w)
    let k := cocharacterMapReal T.a u
    have hmove : B.enlargedTranslation k +ᵥ p = (x, g⁻¹ • v) := by
      apply Prod.ext
      · change (B.enlargedTranslation k).1 +ᵥ x = x
        rw [enlargedTranslation_fst_central hB u, zero_vadd]
      · change (B.enlargedTranslation k).2 + g⁻¹ • w = g⁻¹ • v
        change (B.enlargedTranslation k).2 = _ at hu
        rw [hu, sub_add_cancel]
    have hzero := ht.enlargedTranslation_fst_central hc u
      hB.isSplitComponent.isCentralSplitTorus.2
      hB.isSplitComponent.isCentralSplitTorus.1.1
    rw [← enlargedTranslatedApartmentMap_pair g x v, ← hmove, ha, hv]
    change C.translatedApartmentMap h
      ((C.enlargedTranslation (cocharacterMapReal t k)).1 +ᵥ (a p).1) = _
    rw [hzero, zero_vadd]
    have hh := congrArg Prod.fst (ha p)
    rw [show B.enlargedTranslatedApartmentMap g p = (B.translatedApartmentMap g x, w)
      from enlargedTranslatedApartmentMap_pair g x w] at hh
    exact hh.symm
  have hinv (z : B.EnlargedBuilding) : (θ z).1 = (θ (z.1, 0)).1 := by
    obtain ⟨g, x, hx⟩ := B.exists_smul_apartmentMap z.1
    change B.translatedApartmentMap g x = z.1 at hx
    obtain ⟨y, v⟩ := z
    change B.translatedApartmentMap g x = y at hx
    rw [← hx]
    exact hf g x v 0
  refine ⟨hinv, ⟨?_, ?_⟩⟩
  · intro g y
    have hh := congrArg Prod.fst (hθ.map_smul g (y, 0))
    exact (hinv (g • (y, 0))).symm.trans hh
  · intro g
    obtain ⟨h, t, ht, a, ha, hv⟩ := hθ.apartment g
    refine ⟨h, t, ht, fun x => (a (x, 0)).1, ?_, ?_⟩
    · intro x
      exact (hinv (B.enlargedTranslatedApartmentMap g (x, 0))).symm.trans
        (congrArg Prod.fst (ha (x, 0)))
    · intro v x
      have he := congrArg Prod.fst (hv v (x, 0))
      change (a ((Submodule.Quotient.mk v) +ᵥ x, (B.enlargedTranslation v).2 + 0)).1 =
        (Submodule.Quotient.mk (cocharacterMapReal t v)) +ᵥ (a (x, 0)).1 at he
      rw [add_zero] at he
      rw [← he]
      apply C.translatedApartmentMap_injective hC h
      let x' := (Submodule.Quotient.mk v : TranslationSpace B.i) +ᵥ x
      let c := (B.enlargedTranslation v).2
      have h₁ := congrArg Prod.fst (ha (x', 0))
      have h₂ := congrArg Prod.fst (ha (x', c))
      exact h₁.symm.trans ((hinv (B.enlargedTranslatedApartmentMap g (x', 0))).trans
        ((hinv (B.enlargedTranslatedApartmentMap g (x', c))).symm.trans h₂))

end ProductForm

end Langlands.Geometry.Building.ValuationBuildingData

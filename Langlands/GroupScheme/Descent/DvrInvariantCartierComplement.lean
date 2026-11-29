import Langlands.GroupScheme.Descent.DvrGenericOpenBaseChange
import Langlands.GroupScheme.Descent.InvariantSchematicClosure
import Langlands.AlgebraicGeometry.Picard.DenseAffineCartierComplement
import Langlands.AlgebraicGeometry.ReducedSubscheme
import Langlands.AlgebraicGeometry.SmoothDvrCodimensionOneOpen
import Langlands.AlgebraicGeometry.SmoothDvrPrincipalOpen

/-! # Invariant Cartier complements over generically separable extensions of DVRs -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Picard
open Scheme.IdealSheafData

set_option backward.isDefEq.respectTransparency false

namespace Langlands.GroupScheme.Descent

private theorem vanishingIdeal_support_of_isReduced {X : Scheme.{u}} (I : X.IdealSheafData)
    [IsReduced I.subscheme] : vanishingIdeal I.support = I := by
  apply le_antisymm _ (le_support_iff_le_vanishingIdeal.mp le_rfl)
  obtain ⟨f, hf⟩ := ReducedSubscheme.exists_lift_vanishingIdeal I.subschemeι I.support
    (by rw [range_subschemeι])
  calc
    vanishingIdeal I.support ≤ (f ≫ (vanishingIdeal I.support).subschemeι).ker := by
      simpa only [ker_subschemeι] using
        (Scheme.Hom.le_ker_comp f (vanishingIdeal I.support).subschemeι)
    _ = I := by rw [hf, ker_subschemeι]

variable {R R' : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] [Algebra R R']
  [Module.FaithfullyFlat R R']

local notation "S" => Spec (CommRingCat.of R)
local notation "S'" => Spec (CommRingCat.of R')
local notation "K" => FractionRing R
local notation "K'" => FractionRing R'
local notation "p" => Spec.algebraMap R R'
local instance : Algebra K K' := FractionRing.liftAlgebra R K'

private theorem isReduced_comap_of_generic [Algebra.IsSeparable K K']
    {X Y : Scheme.{u}} [IsLocallyNoetherian X]
    (I : X.IdealSheafData) [IsReduced I.subscheme]
    (f : X ⟶ Spec (CommRingCat.of K)) (a : Y ⟶ X) (b : Y ⟶ S')
    (h : IsPullback a b (f ≫ Spec.algebraMap R K) p) : IsReduced (I.comap a).subscheme := by
  let e := I.comapIso a
  have hi : IsPullback (e.hom ≫ pullback.snd a I.subschemeι)
      (I.comap a).subschemeι I.subschemeι a :=
    (IsPullback.of_hasPullback a I.subschemeι).flip.of_iso' e (Iso.refl _) (Iso.refl _)
      (Iso.refl _) (by simp) (by simp [e]) (by simp) (by simp)
  have : IsLocallyNoetherian I.subscheme := LocallyOfFiniteType.isLocallyNoetherian I.subschemeι
  exact isReduced_pullback_of_separable_dvrFraction R R' (I.subschemeι ≫ f) _
    ((I.comap a).subschemeι ≫ b) (by simpa only [Category.assoc] using hi.paste_vert h)

variable {G : GroupScheme (Spec (CommRingCat.of R'))} (D : Datum (Spec.algebraMap R R') G)

omit [IsDomain R] [IsDiscreteValuationRing R] [Module.FaithfullyFlat R R'] in
private theorem genericOpen_invariant (hp : Function.Injective p) :
    D.source ⁻¹ᵁ (G.X.hom ⁻¹ᵁ SmoothDvrCodimensionOneOpen.genericOpen R') =
      D.target ⁻¹ᵁ (G.X.hom ⁻¹ᵁ SmoothDvrCodimensionOneOpen.genericOpen R') := by
  ext x
  change G.X.hom (D.source x) ≠ IsLocalRing.closedPoint R' ↔
    G.X.hom (D.target x) ≠ IsLocalRing.closedPoint R'
  have hx : G.X.hom (D.source x) = G.X.hom (D.target x) := hp (by
    simpa only [Scheme.Hom.comp_apply] using
      congrArg (fun f : D.relationScheme ⟶ S ↦ f x) D.relation_base)
  rw [hx]

private theorem exists_genericFactor {X : Scheme.{u}} (f : X ⟶ S')
    (h : ∀ x, f x ≠ IsLocalRing.closedPoint R') :
    ∃ g : X ⟶ Spec (CommRingCat.of K), g ≫ Spec.algebraMap R K = f ≫ p := by
  have := dvrFractionSpec_isOpenImmersion R'
  have hmem : Set.range f ⊆ Set.range (Spec.algebraMap R' K') := by
    rintro _ ⟨x, rfl⟩
    rw [dvrFractionSpec_mem_range_iff]
    exact (SmoothDvrAffineOpenGeometry.point_eq_generic_or_closed R' (f x)).resolve_right (h x)
  let g := IsOpenImmersion.lift (Spec.algebraMap R' K') f hmem
  exact ⟨g ≫ Spec.algebraMap K K', by
    rw [Category.assoc, (dvrFractionSpec_isPullback R R').w, ← Category.assoc,
      IsOpenImmersion.lift_fac]⟩

private theorem genericVanishingIdeal_invariant [Algebra.IsSeparable K K']
    [IsLocallyNoetherian G.X.left] {V : G.X.left.Opens}
    (hV : D.source ⁻¹ᵁ V = D.target ⁻¹ᵁ V)
    (hU : D.source ⁻¹ᵁ (G.X.hom ⁻¹ᵁ SmoothDvrCodimensionOneOpen.genericOpen R') =
      D.target ⁻¹ᵁ (G.X.hom ⁻¹ᵁ SmoothDvrCodimensionOneOpen.genericOpen R')) :
    let U := G.X.hom ⁻¹ᵁ SmoothDvrCodimensionOneOpen.genericOpen R'
    let I : U.toScheme.IdealSheafData :=
      vanishingIdeal ⟨((U.ι ⁻¹ᵁ V : U.toScheme.Opens) : Set U.toScheme)ᶜ,
        (U.ι ⁻¹ᵁ V).isOpen.isClosed_compl⟩
    I.comap (D.source ∣_ U) = I.comap ((D.relationScheme.isoOfEq hU).hom ≫ (D.target ∣_ U)) := by
  dsimp only
  let U := G.X.hom ⁻¹ᵁ SmoothDvrCodimensionOneOpen.genericOpen R'
  let Z : Closeds U.toScheme :=
    ⟨((U.ι ⁻¹ᵁ V : U.toScheme.Opens) : Set U.toScheme)ᶜ, (U.ι ⁻¹ᵁ V).isOpen.isClosed_compl⟩
  let I := vanishingIdeal Z
  let a := D.source ∣_ U
  let b := (D.relationScheme.isoOfEq hU).hom ≫ (D.target ∣_ U)
  let j := (D.source ⁻¹ᵁ U).ι
  obtain ⟨f, hf⟩ := exists_genericFactor (R := R) (U.ι ≫ G.X.hom) (fun x ↦ x.2)
  have : IsReduced I.subscheme := ReducedSubscheme.isReduced_vanishingIdeal_subscheme Z
  have ha : IsPullback a (j ≫ D.relationMap ≫ snd p) (f ≫ Spec.algebraMap R K) p := by
    have ha := (isPullback_morphismRestrict D.source U).paste_vert
      (D.source_pullback.paste_vert (IsPullback.of_hasPullback p p))
    simpa only [hf, Category.assoc] using ha
  have hb : IsPullback b (j ≫ D.relationMap ≫ fst p) (f ≫ Spec.algebraMap R K) p := by
    have hb := (D.targetRestrictPullback hU).paste_vert
      (D.target_pullback.paste_vert (IsPullback.of_hasPullback p p).flip)
    simpa only [hf, Category.assoc] using hb
  have : IsReduced (I.comap a).subscheme := isReduced_comap_of_generic I f _ _ ha
  have : IsReduced (I.comap b).subscheme := isReduced_comap_of_generic I f _ _ hb
  have hW : a ⁻¹ᵁ (U.ι ⁻¹ᵁ V) = b ⁻¹ᵁ (U.ι ⁻¹ᵁ V) := by
    have ha' : a ≫ U.ι = j ≫ D.source := morphismRestrict_ι _ _
    have hb' : b ≫ U.ι = j ≫ D.target := (D.targetRestrictPullback hU).w
    ext x
    change U.ι (a x) ∈ V ↔ U.ι (b x) ∈ V
    have ha'' : U.ι (a x) = D.source (j x) := by
      simpa only [Scheme.Hom.comp_apply] using
        congrArg (fun k : (D.source ⁻¹ᵁ U).toScheme ⟶ G.X.left ↦ k x) ha'
    have hb'' : U.ι (b x) = D.target (j x) := by
      simpa only [Scheme.Hom.comp_apply] using
        congrArg (fun k : (D.source ⁻¹ᵁ U).toScheme ⟶ G.X.left ↦ k x) hb'
    rw [ha'', hb'']
    change j x ∈ D.source ⁻¹ᵁ V ↔ j x ∈ D.target ⁻¹ᵁ V
    rw [hV]
  have hs : (I.comap a).support = (I.comap b).support := by
    rw [support_comap, support_comap]
    ext x
    change a x ∈ (I.support : Set U.toScheme) ↔ b x ∈ (I.support : Set U.toScheme)
    rw [coe_support_vanishingIdeal]
    change x ∉ a ⁻¹ᵁ (U.ι ⁻¹ᵁ V) ↔ x ∉ b ⁻¹ᵁ (U.ι ⁻¹ᵁ V)
    rw [hW]
  exact (vanishingIdeal_support_of_isReduced (I.comap a)).symm.trans
    ((congrArg vanishingIdeal hs).trans (vanishingIdeal_support_of_isReduced (I.comap b)))

/-- A fibre-dense invariant affine open in a smooth separated finite-type DVR group
has a reduced invariant effective Cartier complement when the base change is generically separable. -/
theorem Datum.exists_invariantCartierComplement [Algebra.IsSeparable K K']
    [Smooth G.X.hom] [IsSeparated G.X.hom] [QuasiCompact G.X.hom] {V : G.X.left.Opens}
    (hV : D.source ⁻¹ᵁ V = D.target ⁻¹ᵁ V) (hVa : IsAffineOpen V)
    (hVd : FibreGenerizationDense G.X.hom (V : Set G.X.left)) :
    ∃ Z : EffectiveCartierDivisor G.X.left, (Z.ideal.support : Set G.X.left) = (V : Set G.X.left)ᶜ ∧
      Z.ideal.comap D.source = Z.ideal.comap D.target := by
  have hp : Flat p ∧ Surjective p := (flat_and_surjective_SpecMap_iff _).mpr
    (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)
  have : Flat p := hp.1
  have : Surjective p := hp.2
  have : IsLocallyNoetherian G.X.left := LocallyOfFiniteType.isLocallyNoetherian G.X.hom
  have : CompactSpace G.X.left := QuasiCompact.compactSpace_of_compactSpace G.X.hom
  have : IsNoetherian G.X.left := {}
  have : G.X.left.IsSeparated := ⟨by rw [← terminal.comp_from G.X.hom]; infer_instance⟩
  let U := G.X.hom ⁻¹ᵁ SmoothDvrCodimensionOneOpen.genericOpen R'
  let Z : Closeds U.toScheme :=
    ⟨((U.ι ⁻¹ᵁ V : U.toScheme.Opens) : Set U.toScheme)ᶜ, (U.ι ⁻¹ᵁ V).isOpen.isClosed_compl⟩
  let E : Closeds G.X.left := ⟨(V : Set G.X.left)ᶜ, V.isOpen.isClosed_compl⟩
  let I := vanishingIdeal Z
  have : NoetherianSpace U.toScheme := U.ι.isOpenEmbedding.isInducing.noetherianSpace
  have : QuasiCompact U.ι := quasiCompact_of_noetherianSpace_source _
  have hdense : Dense (V : Set G.X.left) := by
    intro x
    obtain ⟨y, hy, _, hyx⟩ := hVd x
    exact closure_mono (Set.singleton_subset_iff.mpr hy) hyx.mem_closure
  have hCart : IsEffectiveCartierIdeal (vanishingIdeal E) :=
    denseAffineComplement_isEffectiveCartierIdeal
      (SmoothDvrCodimensionOneOpen.isDomain_stalk R' G.X.hom)
      (SmoothDvrCodimensionOneOpen.factorial_stalk R' G.X.hom) hVa hdense
  have hclosure : Closeds.closure (U.ι '' (Z : Set U.toScheme)) = E := by
    apply SetLike.coe_injective
    change closure (U.ι '' (Z : Set U.toScheme)) = (E : Set G.X.left)
    apply Set.Subset.antisymm
    · apply closure_minimal _ E.isClosed
      rintro _ ⟨x, hx, rfl⟩
      exact hx
    · intro x hx
      obtain ⟨y, hyx, hyV, hyη⟩ := SmoothDvrPrincipalOpen.exists_generic_generization_not_mem
        G.X hVa (fun x hx ↦ by
          obtain ⟨y, hy, hyx, hgen⟩ := hVd x
          exact ⟨y, hy, hyx.trans hx, hgen⟩) hx
      have hyZ : y ∈ U.ι '' (Z : Set U.toScheme) := ⟨⟨y, hyη⟩, hyV, rfl⟩
      exact closure_mono (Set.singleton_subset_iff.mpr hyZ) hyx.mem_closure
  have hmap : I.map U.ι = vanishingIdeal E := by
    change (vanishingIdeal Z).map U.ι = vanishingIdeal E
    rw [map_vanishingIdeal, hclosure]
  have hU : D.source ⁻¹ᵁ U = D.target ⁻¹ᵁ U :=
    genericOpen_invariant D (injective_of_surjective_dvrSpec p)
  have hI := D.ideal_map_open_invariant hU I (genericVanishingIdeal_invariant D hV hU)
  rw [hmap] at hI
  exact ⟨⟨vanishingIdeal E, hCart⟩, coe_support_vanishingIdeal _, hI⟩

end Langlands.GroupScheme.Descent

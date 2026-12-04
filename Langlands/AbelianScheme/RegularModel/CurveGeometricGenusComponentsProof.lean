import Langlands.AbelianScheme.RegularModel.CurveGeometricGenusAdditivity
import Langlands.AbelianScheme.RegularModel.GeometricIntegralScalarComponents
import Langlands.AbelianScheme.RegularModel.GeometricallyIntegralOfRegularPoint
import Langlands.AbelianScheme.RegularModel.IntegralCurveGeometricGenusBound
import Langlands.AbelianScheme.RegularModel.ReducedNormalizationGenusComparison
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent

/-! # The constant-field comparison and additivity of geometric genus -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace IsLocalRing
open scoped BigOperators

namespace Langlands.AbelianScheme

private theorem smooth_of_normalization_genus_eq_on_integral_cover
    {L I : Type u} [Field L] [Fintype I] {Y : Scheme.{u}} [IsReduced Y]
    (p : Y ⟶ Spec (.of L)) [IsProper p] (U : I → Y.Opens)
    (hU : Pairwise (fun i j ↦ Disjoint (U i) (U j))) (hcover : ⨆ i, U i = ⊤)
    (hEq : let : Y.Over (Spec (.of L)) := ⟨p⟩
      let : Y.reducedNormalization.Over (Spec (.of L)) := ⟨Y.fromReducedNormalization ≫ p⟩
      Scheme.arithmeticGenus L Y.reducedNormalization = Scheme.arithmeticGenus L Y)
    (hlocal : ∀ i,
      let W := (U i).toScheme
      let : W.Over (Spec (.of L)) := ⟨(U i).ι ≫ p⟩
      let : W.reducedNormalization.Over (Spec (.of L)) :=
        ⟨W.fromReducedNormalization ≫ (U i).ι ≫ p⟩
      Scheme.arithmeticGenus L W.reducedNormalization ≤ Scheme.arithmeticGenus L W ∧
      (Scheme.arithmeticGenus L W.reducedNormalization = Scheme.arithmeticGenus L W →
        Smooth ((U i).ι ≫ p))) : Smooth p := by
  let ν := Y.fromReducedNormalization
  let : Y.Over (Spec (.of L)) := ⟨p⟩
  let : Y.reducedNormalization.Over (Spec (.of L)) := ⟨ν ≫ p⟩
  let W (i : I) := (U i).toScheme
  let : ∀ i, (W i).Over (Spec (.of L)) := fun i ↦ ⟨(U i).ι ≫ p⟩
  let : ∀ i, (W i).reducedNormalization.Over (Spec (.of L)) := fun i ↦
    ⟨(W i).fromReducedNormalization ≫ (U i).ι ≫ p⟩
  let a (i : I) := Scheme.arithmeticGenus L (W i).reducedNormalization
  let b (i : I) := Scheme.arithmeticGenus L (W i)
  have hsum : ∑ i, a i = ∑ i, b i :=
    (arithmeticGenus_reducedNormalization_eq_sum_disjoint_opens p U hU hcover).symm.trans
      (hEq.trans (arithmeticGenus_eq_sum_disjoint_opens p U hU hcover))
  have heq := (Finset.sum_eq_sum_iff_of_le (fun i _ ↦ (hlocal i).1)).mp hsum
  rw [← Scheme.Hom.smoothLocus_eq_top_iff, eq_top_iff, ← hcover, iSup_le_iff]
  intro i z hz
  have hi : Smooth ((U i).ι ≫ p) := (hlocal i).2 (heq i (Finset.mem_univ _))
  rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq] at hi
  have hz' : (⟨z, hz⟩ : (U i).toScheme) ∈ (U i).ι ⁻¹ᵁ p.smoothLocus := hi ▸ trivial
  exact hz'

/-- Additivity and the sharp constant-field comparison for geometric genus. -/
theorem curveGeometricGenusComponents : CurveGeometricGenusComponentsStatement.{u} := by
  constructor
  · intro k _ Y p _ _ n e C f hf hC _ hR
    exact curveGeometricGenus_eq_sum_components k p n e C f hf hC hR
  · intro k _ C p _ _ hdim
    let : C.Over (Spec (.of k)) := ⟨p⟩
    let : IsProper (C ↘ Spec (.of k)) := inferInstanceAs (IsProper p)
    let κ := Γ(C, ⊤)
    let : Field κ := (Scheme.isField_globalSections_of_universallyClosed (k := k) (X := C)).toField
    let : Algebra k κ := p.ΓAlgebra
    let : Module.Finite k κ := Scheme.finite_globalSectionsRingHom_of_isProper
    let f := C.toSpecΓ
    let : IsProper f := p.steinFactorization_affine.2.1
    have hf : f ≫ Spec.algebraMap k κ = p := Scheme.toSpecΓ_steinFactorizationBase p
    let L := AlgebraicClosure k
    let b := Spec.algebraMap k L
    let Z := pullback p b
    let q := pullback.snd p b
    let R := Z.nilradical.subscheme
    let r := Z.nilradical.subschemeι
    let qR := r ≫ q
    let : IsReduced R := isReduced_nilradical_subscheme Z
    let : IsProper qR := inferInstanceAs (IsProper (r ≫ q))
    let : R.Over (Spec (.of L)) := ⟨qR⟩
    let : R.reducedNormalization.Over (Spec (.of L)) := ⟨R.fromReducedNormalization ≫ qR⟩
    have hdimZ : topologicalKrullDim Z ≤ 1 :=
      (topologicalKrullDim_pullback_fieldExtension_le k L p).trans hdim.le
    have hdimR : topologicalKrullDim R ≤ 1 :=
      r.isEmbedding.isInducing.topologicalKrullDim_le.trans hdimZ
    have hgen : curveGeometricGenus p = Scheme.arithmeticGenus L R.reducedNormalization :=
      curveGeometricGenus_eq_arithmeticGenus_reducedNormalization p
    have hν : curveGeometricGenus p ≤ Scheme.arithmeticGenus L R :=
      hgen.trans_le (reducedNormalization_genusComparison L qR hdimR).1
    obtain ⟨hle, hlt⟩ := curveGeometricGenus_le_and_lt_of_reduced_baseChange_bound p hdim.le hν
    refine ⟨hle, hlt, ?_⟩
    intro heq hsep hpoint
    obtain ⟨z, hz, hzreg⟩ := hpoint
    let : Algebra.IsSeparable k κ := hsep
    let : LocallyOfFinitePresentation f :=
      Langlands.AlgebraicGeometry.NoetherianValuativeCriterion.locallyOfFinitePresentation_of_isNoetherianRing f
    let : GeometricallyIntegral f := geometricallyIntegral_of_regular_rationalPoint f z hz hzreg
    have hpart := exists_integral_open_partition_of_separable_constants k κ L f
    dsimp only at hpart
    rw [hf] at hpart
    obtain ⟨d, V, hVint, hVdisj, hVcover⟩ := hpart
    let cover := Z.openCoverOfIsOpenCover V hVcover
    let : ∀ i, IsReduced (cover.X i) := fun i ↦ by
      have : IsIntegral (V i).toScheme := hVint i
      exact (inferInstance : IsReduced (V i).toScheme)
    let : IsReduced Z := IsReduced.of_openCover (𝒰 := cover)
    let : Surjective r := ⟨Set.range_eq_univ.mp (by
      show Set.range Z.nilradical.subschemeι = Set.univ
      rw [Z.nilradical.range_subschemeι, Scheme.support_nilradical]; rfl)⟩
    let : IsIso r := isIso_of_isClosedImmersion_of_surjective r
    let U (i : ULift.{u} (Fin d)) := r ⁻¹ᵁ V i.down
    have hUcover : ⨆ i, U i = ⊤ := by
      rw [← r.iSup_preimage_eq_top hVcover]
      exact Equiv.ulift.iSup_comp (g := fun j ↦ r ⁻¹ᵁ V j)
    have hUdisj : Pairwise (fun i j ↦ Disjoint (U i) (U j)) := by
      intro i j hij
      apply Opens.coe_disjoint.mp
      rw [Set.disjoint_left]
      exact fun _ hx hy ↦ Set.disjoint_left.mp (Opens.coe_disjoint.mpr
        (hVdisj (fun h ↦ hij (ULift.ext h)))) hx hy
    let : Z.Over (Spec (.of L)) := ⟨q⟩
    have hbase : Scheme.arithmeticGenus L Z = Scheme.arithmeticGenus k C :=
      Scheme.arithmeticGenus_pullback L
    have hred : Scheme.arithmeticGenus L R = Scheme.arithmeticGenus L Z :=
      arithmeticGenus_eq_of_comp_iso qR q (asIso r) rfl
    have heqR : Scheme.arithmeticGenus L R.reducedNormalization = Scheme.arithmeticGenus L R :=
      hgen.symm.trans (heq.trans (hred.trans hbase).symm)
    have hRsm : Smooth qR := by
      apply smooth_of_normalization_genus_eq_on_integral_cover qR U hUdisj hUcover heqR
      intro i
      let W := (U i).toScheme
      let : IsIntegral (V i.down).toScheme := hVint i.down
      let : IsIso (r ∣_ V i.down) := (isPullback_morphismRestrict r (V i.down)).isIso_fst_of_isIso
      let : IrreducibleSpace W :=
        ((r ∣_ V i.down).homeomorph).irreducibleSpace_iff.mpr inferInstance
      let : IsIntegral W := isIntegral_of_irreducibleSpace_of_isReduced W
      let : IsClosedImmersion (U i).ι := IsClosedImmersion.of_isPreimmersion _ (by
        rw [Scheme.Opens.range_ι]
        exact isClosed_of_disjoint_openCover U hUdisj hUcover i)
      have h := reducedNormalization_genusComparison L ((U i).ι ≫ qR)
        ((U i).ι.isEmbedding.isInducing.topologicalKrullDim_le.trans hdimR)
      exact ⟨h.1, h.2 inferInstance⟩
    have hZsm : Smooth q := by
      have : Smooth (r ≫ q) := hRsm
      rw [← IsIso.inv_hom_id_assoc r q]
      infer_instance
    let : Flat b := by
      rw [Flat.SpecMap_iff]
      exact RingHom.flat_algebraMap_iff.mpr inferInstance
    have hsurj : Surjective b := ⟨fun _ ↦ ⟨closedPoint L, Subsingleton.elim _ _⟩⟩
    exact MorphismProperty.of_isPullback_of_descendsAlong
      (P := @Smooth) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
      (IsPullback.of_hasPullback p b).flip ⟨⟨hsurj, inferInstance⟩, inferInstance⟩ hZsm

end Langlands.AbelianScheme

import Langlands.Representation.Plancherel.DynamicRegularUnitaryInduction
import Langlands.Representation.Plancherel.DynamicRepresentedInductionEvaluation
import Langlands.Representation.Plancherel.ParabolicSquareIntegrableModCenter
import Langlands.Representation.Exponents.TemperedIrreducibleDiscreteSeriesUniquenessProof
import Langlands.Representation.Category.UniverseLift
import Langlands.Representation.Aubert.General.InductionCarrierTransport

/-! # Conjugacy of the discrete inducing data of dynamic normalized inductions -/

noncomputable section

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

universe u uV

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure
open scoped CategoryTheory.MonObj NNReal
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme

namespace Langlands.Plancherel.DynamicDiscreteSupportConjugacy

open Aubert.General Aubert.General.RepresentedParabolic Induction HarishChandraSchwartz
open DynamicOppositeStandardIntertwining DynamicOppositeCanonicalScalar
open DynamicCommonLeviComposition DynamicCommonLeviPresentations
open DynamicCommonLeviPresentationComparison DynamicCommonLeviStructuralComparison

attribute [local instance]
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarIsAffine
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarTopologicalSpace
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarT2Space
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarIsTopologicalGroup
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarT2Space2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarLocallyCompactSpace
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarNonarchimedeanGroup
  DynamicOppositeCanonicalScalar.centralizerClosedImmersion
  DynamicOppositeCanonicalScalar.centralizerAffine
  DynamicOppositeCanonicalScalar.centralizerFiniteType
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarTopologicalSpace2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarNonarchimedeanGroup2

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

section Presentation

variable {χ ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G}
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {a : T.toGrp ⟶ parameterScheme χ}
  (hG : IsConnectedReductive G) (d : ParabolicData χ ψ T a)
  (B : SmoothRep.{0, u, uV} ℂ (levi χ))
  (C : Subgroup (levi χ)) [C.Normal] (hC : C ≤ Subgroup.center (levi χ))
  [MeasurableSpace (levi χ ⧸ C)] [BorelSpace (levi χ ⧸ C)]
  (qMeasure : Measure (levi χ ⧸ C)) [qMeasure.IsHaarMeasure]

include hG d in
/-- Square integrability modulo the actual split center gives square integrability modulo the
full center of the intrinsic Levi points, for every Haar measure. -/
theorem parameterPullback_isSquareIntegrableModCenter
    (hCeq : C = (rationalPoints.map a).range.map
      (parameterHomeomorph χ).toMulEquiv.toMonoidHom)
    (hsq : IsSquareIntegrableModCentralSubgroup C hC B.representation qMeasure)
    [MeasurableSpace (rationalPoints (parameterScheme χ) ⧸
      Subgroup.center (rationalPoints (parameterScheme χ)))]
    [BorelSpace (rationalPoints (parameterScheme χ) ⧸
      Subgroup.center (rationalPoints (parameterScheme χ)))]
    (haar : Measure (rationalPoints (parameterScheme χ) ⧸
      Subgroup.center (rationalPoints (parameterScheme χ)))) [haar.IsHaarMeasure] :
    IsSquareIntegrableModCenter
      (SmoothRep.pullback (parameterHomeomorph χ) B).representation haar := by
  have hCp := parabolicSplitComponentPointHom_range_le_center d.r
  have : (parabolicSplitComponentPointHom d.r).range.Normal :=
    (parabolicSplitComponentPointHom d.r).range.normal_of_le_center hCp
  let : MeasurableSpace (parabolicLeviPointSubgroup d.p d.l ⧸
    (parabolicSplitComponentPointHom d.r).range) := borel _
  have : BorelSpace (parabolicLeviPointSubgroup d.p d.l ⧸
    (parabolicSplitComponentPointHom d.r).range) := ⟨rfl⟩
  obtain ⟨μp, hH, hsq'⟩ := DynamicRegularUnitaryInduction.presentation_isSquareIntegrable
    χ B C hC qMeasure ψ d.r d.realizes d.levi_comp hCeq hsq
  have h := isSquareIntegrableModCenter_pullback_of_modCentralSubgroup d.r hG
    (presentationRepresentation χ ψ d.realizes B) μp hsq' haar
  have hrep : (SmoothRep.pullback (parabolicLeviPointHomeomorph d.r)
      (presentationRepresentation χ ψ d.realizes B)).representation =
      (SmoothRep.pullback (parameterHomeomorph χ) B).representation := by
    apply MonoidHom.ext
    intro m
    change B.representation (leviPointComparison χ ψ d.realizes
      (parabolicLeviPointHomeomorph d.r m)) = B.representation (parameterHomeomorph χ m)
    congr 1
    apply Subtype.ext
    rw [leviPointComparison_coe, parabolicLeviPointHomeomorph_apply_coe, d.levi_comp]
    rfl
  rw [hrep] at h
  exact h

end Presentation

section Conjugacy

variable (hG : IsConnectedReductive G)
  {χ₁ χ₂ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G}
  {T₁ T₂ : CommGroupScheme (Spec (CommRingCat.of F))}
  {a₁ : T₁.toGrp ⟶ parameterScheme χ₁} {a₂ : T₂.toGrp ⟶ parameterScheme χ₂}
  (d₁ : ParabolicData χ₁ χ₁ T₁ a₁) (d₂ : ParabolicData χ₂ χ₂ T₂ a₂)
  (A₁ : SmoothRep.{0, u, uV} ℂ (levi χ₁)) (A₂ : SmoothRep.{0, u, uV} ℂ (levi χ₂))
  (C₁ : Subgroup (levi χ₁)) [C₁.Normal] (hC₁ : C₁ ≤ Subgroup.center (levi χ₁))
  [MeasurableSpace (levi χ₁ ⧸ C₁)] [BorelSpace (levi χ₁ ⧸ C₁)]
  (μ₁ : Measure (levi χ₁ ⧸ C₁)) [μ₁.IsHaarMeasure]
  (C₂ : Subgroup (levi χ₂)) [C₂.Normal] (hC₂ : C₂ ≤ Subgroup.center (levi χ₂))
  [MeasurableSpace (levi χ₂ ⧸ C₂)] [BorelSpace (levi χ₂ ⧸ C₂)]
  (μ₂ : Measure (levi χ₂ ⧸ C₂)) [μ₂.IsHaarMeasure]

include hG d₁ d₂ in
/-- The conjugacy theorem for two presentations with the canonical Levi models. -/
theorem exists_conjugation_of_presentations
    (hCeq₁ : C₁ = (rationalPoints.map a₁).range.map
      (parameterHomeomorph χ₁).toMulEquiv.toMonoidHom)
    (hCeq₂ : C₂ = (rationalPoints.map a₂).range.map
      (parameterHomeomorph χ₂).toMulEquiv.toMonoidHom)
    (hsq₁ : IsSquareIntegrableModCentralSubgroup C₁ hC₁ A₁.representation μ₁)
    (hsq₂ : IsSquareIntegrableModCentralSubgroup C₂ hC₂ A₂.representation μ₂)
    (hi₁ : A₁.IsIrreducible) (hi₂ : A₂.IsIrreducible)
    (hirr : ((normalizedInductionFunctor (decomposition χ₁) (radical_isClosed χ₁)).obj
      A₁).IsIrreducible)
    (f : ((normalizedInductionFunctor (decomposition χ₁)
        (radical_isClosed χ₁)).obj A₁).representation.IntertwiningMap
      ((normalizedInductionFunctor (decomposition χ₂)
        (radical_isClosed χ₂)).obj A₂).representation)
    (hf : Function.Injective f) :
    ∃ g : rationalPoints G, ∃ hg : ∀ x : rationalPoints G, x ∈ levi χ₁ ↔ g * x * g⁻¹ ∈ levi χ₂,
      ∃ E : A₁ ≃ₗ[ℂ] A₂, ∀ (m : levi χ₁) (x : A₁),
        E (A₁.representation m x) =
          A₂.representation ⟨g * m * g⁻¹, (hg m).mp m.property⟩ (E x) := by
  let B₁ := SmoothRep.universeLift.{u} A₁
  let B₂ := SmoothRep.universeLift.{u} A₂
  let E₁ := SmoothRep.universeLiftEquiv.{u} A₁
  let E₂ := SmoothRep.universeLiftEquiv.{u} A₂
  have hB₁ : B₁.IsIrreducible := (SmoothRep.isIrreducible_universeLift_iff A₁).mpr hi₁
  have hB₂ : B₂.IsIrreducible := (SmoothRep.isIrreducible_universeLift_iff A₂).mpr hi₂
  have hsqB₁ : IsSquareIntegrableModCentralSubgroup C₁ hC₁ B₁.representation μ₁ :=
    isSquareIntegrableModCentralSubgroup_of_equiv C₁ hC₁ E₁ μ₁ hsq₁
  have hsqB₂ : IsSquareIntegrableModCentralSubgroup C₂ hC₂ B₂.representation μ₂ :=
    isSquareIntegrableModCentralSubgroup_of_equiv C₂ hC₂ E₂ μ₂ hsq₂
  let N₁ := normalizedInductionEquivOfEquiv (decomposition χ₁) (radical_isClosed χ₁) E₁
  let N₂ := normalizedInductionEquivOfEquiv (decomposition χ₂) (radical_isClosed χ₂) E₂
  let π := (normalizedInductionFunctor (decomposition χ₁) (radical_isClosed χ₁)).obj B₁
  have hπ : π.IsIrreducible := (isIrreducible_iff_of_equiv N₁).mp hirr
  let σ₁ := SmoothRep.pullback (parameterHomeomorph χ₁) B₁
  let σ₂ := SmoothRep.pullback (parameterHomeomorph χ₂) B₂
  have hσ₁ : σ₁.IsIrreducible := (SmoothRep.isIrreducible_pullbackFunctor_obj_iff _ B₁).mpr hB₁
  have hσ₂ : σ₂.IsIrreducible := (SmoothRep.isIrreducible_pullbackFunctor_obj_iff _ B₂).mpr hB₂
  let R₁ := (normalizedInductionLeviEquiv (decomposition χ₁) (radical_isClosed χ₁)
    (radical_unimodular χ₁ hG) B₁).trans (representedDynamicInductionEquiv hG d₁ rfl B₁).symm
  let R₂ := (normalizedInductionLeviEquiv (decomposition χ₂) (radical_isClosed χ₂)
    (radical_unimodular χ₂ hG) B₂).trans (representedDynamicInductionEquiv hG d₂ rfl B₂).symm
  let f₂ := R₂.toIntertwiningMap.comp (N₂.toIntertwiningMap.comp
    (f.comp N₁.symm.toIntertwiningMap))
  have hf₂ : Function.Injective f₂ :=
    R₂.injective.comp (N₂.injective.comp (hf.comp N₁.symm.injective))
  obtain ⟨g, φ, hφ, E', hE'⟩ := temperedIrreducibleDiscreteSeriesUniqueness.{u, max uV u}
    F G hG π hπ d₁.P (parameterScheme χ₁) d₁.U d₁.p d₁.l d₁.n d₁.r.isCompatible.parabolic
    d₁.r.isCompatible.levi d₁.radical (multiplication_isIso hG d₁) σ₁ hσ₁
    (fun haar => parameterPullback_isSquareIntegrableModCenter hG d₁ B₁ C₁ hC₁ μ₁ hCeq₁
      hsqB₁ haar)
    ⟨R₁.toIntertwiningMap, R₁.injective⟩
    d₂.P (parameterScheme χ₂) d₂.U d₂.p d₂.l d₂.n d₂.r.isCompatible.parabolic
    d₂.r.isCompatible.levi d₂.radical (multiplication_isIso hG d₂) σ₂ hσ₂
    (fun haar => parameterPullback_isSquareIntegrableModCenter hG d₂ B₂ C₂ hC₂ μ₂ hCeq₂
      hsqB₂ haar)
    ⟨f₂, hf₂⟩
  have hpoint (m : rationalPoints (parameterScheme χ₁)) :
      (parameterHomeomorph χ₂ (rationalPoints.map φ.hom m) : rationalPoints G) =
        g * (parameterHomeomorph χ₁ m : rationalPoints G) * g⁻¹ := by
    have h1 : (parameterHomeomorph χ₂ (rationalPoints.map φ.hom m) : rationalPoints G) =
        rationalPoints.map (φ.hom ≫ d₂.l ≫ d₂.p) m := by
      rw [RationalPointFamily.rationalPoints_map_comp_apply, d₂.levi_comp]
      rfl
    have h2 : (parameterHomeomorph χ₁ m : rationalPoints G) =
        rationalPoints.map (d₁.l ≫ d₁.p) m := by
      rw [d₁.levi_comp]
      rfl
    rw [h1, hφ, ← Category.assoc, RationalPointFamily.rationalPoints_map_comp_apply,
      rationalPoints_map_innerIso, h2]
    rfl
  have hg : ∀ x : rationalPoints G, x ∈ levi χ₁ ↔ g * x * g⁻¹ ∈ levi χ₂ := by
    intro x
    constructor
    · intro hx
      have h := hpoint ((parameterHomeomorph χ₁).symm ⟨x, hx⟩)
      rw [ContinuousMulEquiv.apply_symm_apply] at h
      rw [← h]
      exact Subtype.property _
    · intro hx
      let m₂ := (parameterHomeomorph χ₂).symm ⟨g * x * g⁻¹, hx⟩
      have h := hpoint (rationalPoints.map φ.inv m₂)
      have hm : rationalPoints.map φ.hom (rationalPoints.map φ.inv m₂) = m₂ := by
        rw [← RationalPointFamily.rationalPoints_map_comp_apply, φ.inv_hom_id]
        rfl
      rw [hm, ContinuousMulEquiv.apply_symm_apply] at h
      have hx' : x = (parameterHomeomorph χ₁ (rationalPoints.map φ.inv m₂) :
          rationalPoints G) := by
        have h' : g * x * g⁻¹ = g * (parameterHomeomorph χ₁ (rationalPoints.map φ.inv m₂) :
            rationalPoints G) * g⁻¹ := h
        exact mul_left_cancel (mul_right_cancel h')
      rw [hx']
      exact Subtype.property _
  refine ⟨g, hg, (ULift.moduleEquiv.symm.trans E').trans ULift.moduleEquiv, ?_⟩
  intro m x
  have hm := hE' ((parameterHomeomorph χ₁).symm m) (ULift.up x)
  have hm₂ : parameterHomeomorph χ₂ (rationalPoints.map φ.hom ((parameterHomeomorph χ₁).symm m)) =
      ⟨g * m * g⁻¹, (hg m).mp m.property⟩ := by
    apply Subtype.ext
    rw [hpoint, ContinuousMulEquiv.apply_symm_apply]
  change (E' (ULift.up (A₁.representation m x))).down =
    A₂.representation ⟨g * m * g⁻¹, (hg m).mp m.property⟩ (E' (ULift.up x)).down
  rw [← hm₂]
  have hm' : E' (ULift.up (A₁.representation
      (parameterHomeomorph χ₁ ((parameterHomeomorph χ₁).symm m)) x)) =
      ULift.up (A₂.representation (parameterHomeomorph χ₂
        (rationalPoints.map φ.hom ((parameterHomeomorph χ₁).symm m))) (E' (ULift.up x)).down) :=
    hm
  rw [ContinuousMulEquiv.apply_symm_apply] at hm'
  rw [hm']

end Conjugacy

/-- **Conjugacy of discrete inducing data, dynamic form** (Waldspurger III.4.1 and the
uniqueness of the discrete support; Renard VII.2.6). -/
theorem exists_conjugation_of_normalizedInduction_embedding (hG : IsConnectedReductive G)
    (χ₁ χ₂ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
    (A₁ : SmoothRep.{0, u, uV} ℂ (levi χ₁)) (A₂ : SmoothRep.{0, u, uV} ℂ (levi χ₂))
    (C₁ : Subgroup (levi χ₁)) [hCN₁ : C₁.Normal] (hC₁ : C₁ ≤ Subgroup.center (levi χ₁))
    [mC₁ : MeasurableSpace (levi χ₁ ⧸ C₁)] [bC₁ : BorelSpace (levi χ₁ ⧸ C₁)]
    (μ₁ : Measure (levi χ₁ ⧸ C₁)) [hmu₁ : μ₁.IsHaarMeasure]
    (C₂ : Subgroup (levi χ₂)) [hCN₂ : C₂.Normal] (hC₂ : C₂ ≤ Subgroup.center (levi χ₂))
    [mC₂ : MeasurableSpace (levi χ₂ ⧸ C₂)] [bC₂ : BorelSpace (levi χ₂ ⧸ C₂)]
    (μ₂ : Measure (levi χ₂ ⧸ C₂)) [hmu₂ : μ₂.IsHaarMeasure]
    (hsplit₁ : ActualCommonLeviV3.IsActualSplitCenter χ₁ C₁)
    (hsplit₂ : ActualCommonLeviV3.IsActualSplitCenter χ₂ C₂)
    (hsq₁ : IsSquareIntegrableModCentralSubgroup C₁ hC₁ A₁.representation μ₁)
    (hsq₂ : IsSquareIntegrableModCentralSubgroup C₂ hC₂ A₂.representation μ₂)
    (hi₁ : A₁.IsIrreducible) (hi₂ : A₂.IsIrreducible)
    (hirr : ((normalizedInductionFunctor (decomposition χ₁) (radical_isClosed χ₁)).obj
      A₁).IsIrreducible)
    (f : ((normalizedInductionFunctor (decomposition χ₁)
        (radical_isClosed χ₁)).obj A₁).representation.IntertwiningMap
      ((normalizedInductionFunctor (decomposition χ₂)
        (radical_isClosed χ₂)).obj A₂).representation)
    (hf : Function.Injective f) :
    ∃ g : rationalPoints G, ∃ hg : ∀ x : rationalPoints G, x ∈ levi χ₁ ↔ g * x * g⁻¹ ∈ levi χ₂,
      ∃ E : A₁ ≃ₗ[ℂ] A₂, ∀ (m : levi χ₁) (x : A₁),
        E (A₁.representation m x) =
          A₂.representation ⟨g * m * g⁻¹, (hg m).mp m.property⟩ (E x) := by
  obtain ⟨T₁, a₁, ha₁, hCeq₁⟩ := hsplit₁
  obtain ⟨T₂, a₂, ha₂, hCeq₂⟩ := hsplit₂
  exact exists_conjugation_of_presentations hG (parabolicData χ₁ χ₁ hG rfl T₁ a₁ ha₁)
    (parabolicData χ₂ χ₂ hG rfl T₂ a₂ ha₂) A₁ A₂ C₁ hC₁ μ₁ C₂ hC₂ μ₂ hCeq₁ hCeq₂ hsq₁ hsq₂
    hi₁ hi₂ hirr f hf


end Langlands.Plancherel.DynamicDiscreteSupportConjugacy

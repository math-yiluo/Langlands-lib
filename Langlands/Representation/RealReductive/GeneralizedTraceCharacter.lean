import Langlands.Representation.RealReductive.AdmissibleTraceDistribution
import Langlands.Representation.RealReductive.SingularTranslationAdmissibleLimit

/-! # The trace character of a generalized central block -/

noncomputable section

open Filter Langlands.Analysis.OperatorIdeals Langlands.Archimedean
  Langlands.CompactRepresentativeWeights Langlands.FiniteVectors Langlands.LinearLieGroup
  MeasureTheory UniversalEnvelopingAlgebra
open scoped ContDiff Manifold Topology

set_option autoImplicit false

namespace Langlands.RealReductive

open private operatorTrace_eq_trace_of_dense_range from
  Langlands.Representation.RealReductive.TensoringProjectedTrace

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

private theorem trace_comp_of_generalized {V : Type*} [AddCommGroup V] [Module ℂ V]
    (S P : Module.End ℂ V) [FiniteDimensional ℂ S.range] (c : ℂ)
    (hSP : ∀ x, S (P x) = P (S x)) (hP : ∀ x, ∃ n : ℕ, ((P - c • 1) ^ n) x = 0) :
    ∃ L M : Module.End ℂ S.range, (∀ x, (L x).val = S x.val) ∧
      (∀ x, (M x).val = S (P x.val)) ∧
      LinearMap.trace ℂ _ M = c * LinearMap.trace ℂ _ L := by
  let W := S.range
  let L : Module.End ℂ W := (S.comp W.subtype).codRestrict W (fun x => ⟨x.val, rfl⟩)
  have hPW (x : W) : P x.val ∈ W := by
    obtain ⟨x, y, rfl⟩ := x
    exact ⟨P y, hSP y⟩
  let U : Module.End ℂ W := (P.comp W.subtype).codRestrict W hPW
  have hLU : Commute L U := LinearMap.ext fun x => Subtype.ext (hSP x.val)
  refine ⟨L, L.comp U, fun _ => rfl, fun _ => rfl,
    LinearMap.trace_comp_eq_mul_of_commute_of_isNilpotent c hLU ?_⟩
  rw [Algebra.algebraMap_eq_smul_one]
  refine ⟨U.maxUnifEigenspaceIndex c, LinearMap.ext fun x => ?_⟩
  have hx : x ∈ U.genEigenspace c ⊤ := by
    obtain ⟨n, hn⟩ := hP x.val
    refine Module.End.mem_genEigenspace_top.mpr ⟨n, LinearMap.mem_ker.mpr (Subtype.ext ?_)⟩
    have hp (k : ℕ) : (((U - c • 1) ^ k) x).val = ((P - c • 1) ^ k) x.val := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
        exact congrArg (fun v => P v - c • v) ih
    exact (hp n).trans hn
  rw [Module.End.genEigenspace_top_eq_maxUnifEigenspaceIndex, Module.End.genEigenspace_nat] at hx
  exact LinearMap.mem_ker.mp hx

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {π : HilbertRepresentation.{v, w} G} {ξ : R.envelopingCenter →ₐ[ℂ] ℂ}

local notation "I" => 𝓘(ℝ, R.lieAlgebra)
local notation "Kc" => R.maximalCompact
local notation "Hπ" => harishChandraSpace R π.toFrechet
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup I ∞ G := R.lieGroup ∞
private local instance : LieGroup I (minSmoothness ℝ 3) G := R.lieGroup _

/-- The entire canonical Harish-Chandra module belongs to one generalized central block. -/
def HasGeneralizedInfinitesimalCharacter (R : RealReductiveGroup 𝔸 G)
    (π : HilbertRepresentation.{v, w} G) (ξ : R.envelopingCenter →ₐ[ℂ] ℂ) : Prop :=
  ∀ x, x ∈ generalizedEigenspace (harishChandraLieAction R π.toFrechet) ξ

set_option backward.isDefEq.respectTransparency false in
theorem RealReductiveGroup.IsAdmissibleHilbertTensoringImage.hasGeneralizedInfinitesimalCharacter
    {δ F : HilbertRepresentation.{v, w} G}
    (h : R.IsAdmissibleHilbertTensoringImage δ F π ξ) :
    HasGeneralizedInfinitesimalCharacter R π ξ := by
  obtain ⟨_, i, hinj, _, hi, hr⟩ := h
  intro x
  rw [mem_generalizedEigenspace]
  intro z
  let d := tensorLieAction (harishChandraLieAction R δ.toFrechet) (harishChandraLieAction R F.toFrechet)
  let a := lift ℂ d z.val - ξ z • 1
  let b := lift ℂ (harishChandraLieAction R π.toFrechet) z.val - ξ z • 1
  have hm (v : Hπ) : i (b v) = a (i v) := by
    simp only [a, b, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub, map_smul]
    rw [lift_apply_map_of_intertwines _ d i hi]
  have hp (k : ℕ) : i ((b ^ k) x) = (a ^ k) (i x) := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [pow_succ', Module.End.mul_apply, hm, ih]
  have hx : i x ∈ generalizedEigenspace d ξ := hr ▸ LinearMap.mem_range_self i x
  obtain ⟨n, hn⟩ := mem_generalizedEigenspace.mp hx z
  exact ⟨n, hinj (((hp n).trans hn).trans (map_zero i).symm)⟩

variable [MeasurableSpace G] [BorelSpace G] [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    {μ : Measure R.zeroGroup} [μ.IsHaarMeasure] {χ : R.splitComponent →* ℂˣ}

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
private theorem trace_central_finite (hR : R.IsInnerType)
    (h₀ : R.zeroGroup = ⊤) (hs : R.lieSplitComponent = ⊥)
    (hadm : IsAdmissibleLC π.action R.maximalCompact)
    (hξ : HasGeneralizedInfinitesimalCharacter R π ξ)
    (z : R.envelopingCenter) (f : TestFunction R χ)
    (hfin : FiniteDimensional ℂ (integratedOperator π μ f).toLinearMap.range)
    (hr : (integratedOperator π μ f).toLinearMap.range ≤ Hπ) :
    operatorTrace (integratedOperator π μ (R.fullSliceEnvelopingTest h₀ hs z.val f)) =
      ξ z * operatorTrace (integratedOperator π μ f) := by
  let P := harishChandraCenterAction R π.toFrechet z
  let S := harishChandraOperator π (integratedOperator π μ f) hr
  let q := R.fullSliceEnvelopingTest h₀ hs z.val f
  have hK (k : Kc) (x : Hπ) : P (harishChandraKAction R π.toFrechet k x) =
      harishChandraKAction R π.toFrechet k (P x) := by
    have h := rep_lift_eq R (isGKModule_harishChandra R π.toFrechet) k z.val x
    rw [innerTypeEnvelopingCenter 𝔸 G R hR (k : G) z.val z.property] at h
    exact h.symm
  have hL (X : R.complexLieAlgebra) (x : Hπ) : P (harishChandraLieAction R π.toFrechet X x) =
      harishChandraLieAction R π.toFrechet X (P x) := by
    let D := lift ℂ (harishChandraLieAction R π.toFrechet)
    have hz : Commute z.val (ι ℂ X) := ((Subalgebra.mem_center_iff.mp z.property) _).symm
    have h := congrArg (fun A : Module.End ℂ Hπ => A x) ((hz.map D).eq)
    change D z.val (harishChandraLieAction R π.toFrechet X x) =
      harishChandraLieAction R π.toFrechet X (D z.val x)
    simpa only [D, Module.End.mul_apply, lift_ι_apply] using h
  have hSP (x : Hπ) : S (P x) = P (S x) :=
    integratedOperator_intertwines_harishChandra π μ π hadm hadm
      (isHarishChandraModuleOf_harishChandra R π.toFrechet)
      (isHarishChandraModuleOf_harishChandra R π.toFrechet) P hK hL f x (S x) (S (P x)) rfl rfl
  have hq (x : Hπ) : integratedOperator π μ q x.val = (S (P x)).val := by
    rw [hSP]
    exact R.integratedOperator_envelopingTest_apply_of_fullSlice π μ h₀ hs z.val f x.val (S x) rfl
  let W := S.range
  let B := (integratedOperator π μ f).toLinearMap.range
  let e : W →ₗ[ℂ] B := ((Hπ).subtype.comp W.subtype).codRestrict B (by
    rintro ⟨x, y, rfl⟩
    exact ⟨y.val, rfl⟩)
  let : FiniteDimensional ℂ S.range := FiniteDimensional.of_injective e (by
    intro x y he
    exact Subtype.ext (Subtype.ext (congrArg (fun z : B => z.val) he)))
  obtain ⟨L, M, hL', hM, htr⟩ := trace_comp_of_generalized S P (ξ z) hSP
    (fun x => mem_generalizedEigenspace.mp (hξ x) z)
  have ht := operatorTrace_eq_trace_of_dense_range (integratedOperator π μ f)
    Hπ (dense_harishChandraSpace R π.toFrechet) (Hπ).subtype Subtype.val_injective W L
    (fun x => ⟨S x, ⟨x, rfl⟩, rfl⟩) (fun y => congrArg Subtype.val (hL' y).symm)
  have ht' := operatorTrace_eq_trace_of_dense_range (integratedOperator π μ q)
    Hπ (dense_harishChandraSpace R π.toFrechet) (Hπ).subtype Subtype.val_injective W M
    (fun x => ⟨S (P x), ⟨P x, rfl⟩, (hq x).symm⟩)
    (fun y => (hq y.val).trans (congrArg Subtype.val (hM y).symm))
  exact ht'.trans (htr.trans (congrArg (ξ z * ·) ht.symm))

set_option backward.isDefEq.respectTransparency false in
/-- Central differentiation of the trace sees the scalar part even when the
central action on the representation has a nilpotent part. -/
theorem HasGeneralizedInfinitesimalCharacter.trace_central
    (hξ : HasGeneralizedInfinitesimalCharacter R π ξ) (hR : R.IsInnerType)
    (h₀ : R.zeroGroup = ⊤) (hs : R.lieSplitComponent = ⊥)
    (hadm : IsAdmissibleLC π.action R.maximalCompact)
    (z : R.envelopingCenter) (f : TestFunction R χ)
    (hf : IsTraceClass (integratedOperator π μ f))
    (hq : IsTraceClass (integratedOperator π μ (R.fullSliceEnvelopingTest h₀ hs z.val f))) :
    operatorTrace (integratedOperator π μ (R.fullSliceEnvelopingTest h₀ hs z.val f)) =
      ξ z * operatorTrace (integratedOperator π μ f) := by
  let : T2Space G := R.isEmbedding.t2Space
  let ν : Measure Kc := Measure.haarMeasure ⊤
  let : ν.IsHaarMeasure := Measure.isHaarMeasure_haarMeasure _
  let : IsProbabilityMeasure ν := ⟨by
    simpa only [TopologicalSpace.PositiveCompacts.coe_top] using
      Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts Kc))⟩
  obtain ⟨a, _, _, ha, hfinite⟩ := exists_finiteWeights_chartTail (R := R) ν
  let q := R.fullSliceEnvelopingTest h₀ hs z.val f
  have hlim := operatorTrace_compactWeightedOrbit_tendsto I ν π.action π.continuous_action a ha _ hf
  have hlim' := operatorTrace_compactWeightedOrbit_tendsto I ν π.action π.continuous_action a ha _ hq
  refine tendsto_nhds_unique (hlim'.congr ?_) (hlim.const_mul (ξ z))
  intro n
  rw [← R.integratedOperator_fullSliceLeftAverage ν π μ h₀ hs f (a n),
    ← R.integratedOperator_fullSliceLeftAverage ν π μ h₀ hs q (a n),
    ← R.fullSliceEnvelopingTest_leftAverage ν hR h₀ hs z f (a n)]
  obtain ⟨hfin, hr⟩ := integratedOperator_range_fullSliceLeftAverage π μ ν h₀ hs hadm f (a n) (hfinite n)
  exact trace_central_finite hR h₀ hs hadm hξ z _ hfin hr

open Langlands.Analysis Langlands.Geometry.Manifold Langlands.Algebra
local notation "Test" => ManifoldTestFunction I G

set_option backward.isDefEq.respectTransparency false in
/-- The trace distribution of a generalized block is a joint eigendistribution. -/
theorem HasGlobalCharacter.hasDistributionCentralCharacter_of_generalized
    (hR : R.IsInnerType) (h₀ : R.zeroGroup = ⊤) (hs : R.lieSplitComponent = ⊥)
    (hadm : IsAdmissibleLC π.action R.maximalCompact)
    (h : HasGlobalCharacter R π (μ.map (R.fullSliceEquiv h₀)))
    (hξ : HasGeneralizedInfinitesimalCharacter R π ξ) :
    HasDistributionCentralCharacter h.manifoldTrace (R.expChartCentralCharacter ξ) := by
  let := R.t2Space
  let := R.secondCountableTopology
  let m := μ.map (R.fullSliceEquiv h₀)
  let : m.IsHaarMeasure := h.1
  let B := integratedManifoldTestAction I π.action π.continuous_action m
  let E := R.fullSliceTestEquiv (χ := 1) h₀ hs
  have hB (f : Test) : B f = integratedOperator π μ (E f) :=
    ContinuousLinearMap.ext fun v => (R.integratedOperator_fullSliceTestEquiv h₀ hs μ π f v).symm
  intro z f
  let e := LieEnvelopingEquiv.center R.expChartEnvelopingEquiv
  let z₀ := e.symm z
  have hz : R.chartEnvelopingHom z₀.val = z.val :=
    (R.chartEnvelopingHom_eq_expChartEnvelopingEquiv _).trans
      (congrArg Subtype.val (e.apply_symm_apply z))
  have he : E (leftRegularTestEnvelopingAction I z.val f) =
      R.fullSliceEnvelopingTest h₀ hs z₀.val (E f) := by rw [← hz]; rfl
  rw [(h.manifoldTrace_apply _).2, (h.manifoldTrace_apply f).2]
  change operatorTrace (B _) = ξ z₀ * operatorTrace (B f)
  rw [hB, he, hB]
  apply hξ.trace_central hR h₀ hs hadm
  · rw [← hB]
    exact (h.manifoldTrace_apply f).1
  · rw [← he, ← hB]
    exact (h.manifoldTrace_apply _).1

end Langlands.RealReductive

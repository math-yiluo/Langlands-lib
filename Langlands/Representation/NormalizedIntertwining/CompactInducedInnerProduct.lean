import Langlands.Representation.NormalizedIntertwining.AdjacentIntegralComparison
import Langlands.Representation.NormalizedIntertwining.WeylPairingCovariance
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # The compact inner product on induced sections -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear MeasureTheory
open scoped ComplexConjugate _root_.Topology

universe uF uV

variable {p N : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {T : F.TopologicalData}
  {B : BlockShape N} {π : Blocks.{uF, uV} T B} {s : Fin B.length → ℂ}

private theorem isLocallyConstant_compactRestriction (f : induced T B π s) :
    letI := T.topology
    IsLocallyConstant (compactRestriction f) := by
  let := T.topology
  let := T.generalLinearTopologicalGroup N
  obtain ⟨J, hJ⟩ := exists_openSubgroup_inducedEval_mul f
  apply (IsLocallyConstant.iff_eventually_eq _).2
  intro k
  have ho : IsOpen {l : maximalCompact T N | (k : GeneralLinear N F.Carrier)⁻¹ * l.val ∈ J} :=
    J.isOpen.preimage (continuous_const.mul continuous_subtype_val)
  filter_upwards [ho.mem_nhds (by simp)] with l hl
  exact (congrArg (inducedEval f) (mul_inv_cancel_left (k : GeneralLinear N F.Carrier) l.val)).symm.trans
    (hJ k ((k : GeneralLinear N F.Carrier)⁻¹ * l.val) hl)

private theorem continuous_compactInner (b : InnerProductSpace.Core ℂ (BlockTensor T B π))
    (f g : induced T B π s) :
    letI := T.topology
    Continuous (fun k : maximalCompact T N => b.inner (compactRestriction f k) (compactRestriction g k)) := by
  let := T.topology
  apply IsLocallyConstant.continuous
  apply (IsLocallyConstant.iff_eventually_eq _).2
  intro k
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).1 (isLocallyConstant_compactRestriction f) k,
    (IsLocallyConstant.iff_eventually_eq _).1 (isLocallyConstant_compactRestriction g) k] with l hl hl'
  rw [hl, hl']

section Integral

variable [MeasurableSpace (maximalCompact T N)]
  [letI := T.topology; BorelSpace (maximalCompact T N)]
  (μ : Measure (maximalCompact T N)) [IsFiniteMeasure μ]
  [openPos : letI := T.topology; Measure.IsOpenPosMeasure μ]

omit openPos in
private theorem integrable_compactInner (b : InnerProductSpace.Core ℂ (BlockTensor T B π))
    (f g : induced T B π s) :
    Integrable (fun k : maximalCompact T N => b.inner (compactRestriction f k) (compactRestriction g k)) μ := by
  let := T.topology
  let := isTopologicalRing T
  let := T.fieldT2
  let : CompactSpace (maximalCompact T N) :=
    isCompact_iff_compactSpace.mp (GeneralLinearGroup.isCompact_integralSubgroup _ _ T.isCompact_integers)
  exact BoundedContinuousFunction.integrable μ
    (BoundedContinuousFunction.mkOfCompact ⟨_, continuous_compactInner b f g⟩)

/-- Integrate the tensor inner product on restrictions of induced sections to the
maximal compact subgroup. Iwasawa decomposition makes this form definite. -/
@[instance_reducible]
def compactInducedCore (b : InnerProductSpace.Core ℂ (BlockTensor T B π))
    (s : Fin B.length → ℂ) : InnerProductSpace.Core ℂ (induced T B π s) where
  inner f g := ∫ k, b.inner (compactRestriction f k) (compactRestriction g k) ∂μ
  conj_inner_symm f g := by
    rw [← integral_conj]
    exact integral_congr_ae (Filter.Eventually.of_forall fun k =>
      b.conj_inner_symm (compactRestriction f k) (compactRestriction g k))
  re_inner_nonneg f := by
    rw [← integral_re (integrable_compactInner μ b f f)]
    exact integral_nonneg fun k => b.re_inner_nonneg (compactRestriction f k)
  add_left f g h := by
    change (∫ k, b.inner (compactRestriction f k + compactRestriction g k)
      (compactRestriction h k) ∂μ) = _
    simp_rw [b.add_left]
    exact integral_add (integrable_compactInner μ b f h) (integrable_compactInner μ b g h)
  smul_left f g c := by
    change (∫ k, b.inner (c • compactRestriction f k) (compactRestriction g k) ∂μ) = _
    simp_rw [b.smul_left]
    exact integral_const_mul _ _
  definite f hf := by
    let := T.topology
    let : InnerProductSpace.Core ℂ (BlockTensor T B π) := b
    have hzero : (∫ k, (b.inner (compactRestriction f k) (compactRestriction f k)).re ∂μ) = 0 := by
      change (∫ k, RCLike.re (b.inner (compactRestriction f k) (compactRestriction f k)) ∂μ) = 0
      rw [integral_re (integrable_compactInner μ b f f), hf]
      rfl
    have hae : (fun k => (b.inner (compactRestriction f k) (compactRestriction f k)).re) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg
        (fun k => b.re_inner_nonneg (compactRestriction f k))
        (integrable_compactInner μ b f f).re).mp hzero
    have he := Measure.eq_of_ae_eq hae
      (Complex.continuous_re.comp (continuous_compactInner b f f)) continuous_const
    apply compactRestriction_injective s
    funext k
    exact (InnerProductSpace.Core.normSq_eq_zero (𝕜 := ℂ)).mp (congrFun he k)

theorem compactInducedCore_inner (b : InnerProductSpace.Core ℂ (BlockTensor T B π))
    (f g : induced T B π s) :
    (compactInducedCore μ b s).inner f g =
      ∫ k, b.inner (inducedEval f k.val) (inducedEval g k.val) ∂μ := rfl

theorem compactInducedCore_extendParameterEquiv (b : InnerProductSpace.Core ℂ (BlockTensor T B π))
    (t : Fin B.length → ℂ) (f g : induced T B π s) :
    (compactInducedCore μ b t).inner (extendParameterEquiv π s t f) (extendParameterEquiv π s t g) =
      (compactInducedCore μ b s).inner f g := by
  change (∫ k, b.inner (compactRestriction (extendParameterEquiv π s t f) k)
    (compactRestriction (extendParameterEquiv π s t g) k) ∂μ) = _
  rw [compactRestriction_extendParameterEquiv, compactRestriction_extendParameterEquiv]
  rfl

end Integral

end Langlands.NormalizedIntertwining

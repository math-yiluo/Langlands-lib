import Langlands.Endoscopy.Real.UnitaryClozel
import Langlands.Endoscopy.Real.UnitaryNormalization

/-! # A common realization of Clozel's regular formula and the two normalization factors -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Real.Unitary
open Parameter HarmonicAnalysis SimultaneousTransfer RealReductive MeasureTheory

universe u v w t r s

variable {n : ℕ} {d : Discrete (n+1)} {ψ : UnitaryAdditiveCharacter ℝ}
  {X Y : Tests.{u,v}} {D : Geometry (n+1) ψ X Y}
  {belongs : Discrete (n+1) → HilbertRepresentation.{0,r} (groupU (n+1)) → Prop}
  {L : LinearSide.{u,v,w,t} d ψ D.source}

/-- The minimal-type operator on this principal series with its bounded extension. -/
structure ClozelExtension (L : LinearSide.{u,v,w,t} d ψ D.source) where
  minimal : ClozelOperator L.ρ
  same : minimal.m = L.m
  bounded : L.hilbert.Space →L[ℂ] L.hilbert.Space
  extendsA : ∀ v, bounded (L.embed v) = L.embed (minimal.A v)

def ClozelExtension.comparison (A : ClozelExtension L) : ComparisonOperator L where
  A := A.minimal.A
  intertwining := A.minimal.intertwining
  involutive := A.minimal.involutive
  op := A.bounded
  extendsA := A.extendsA

/-- Determine a geometric multiplier on all regular rows and test the minimal-type
extension on the Whittaker functional against the inverse of that multiplier. -/
def ClozelScalarStatement (A : ClozelExtension L) (R : NormTransfer D) : Prop :=
  ∃ b : ℂˣ, GeometricMultiplier R b ∧ ∀ v,
    L.ℓ.val (A.minimal.A v) = clozelSign (n+1) / (b : ℂ) * L.ℓ.val v

theorem clozelScalar_iff (A : ClozelExtension L) (R : NormTransfer D) :
    ClozelScalarStatement A R ↔ ScalarComparisonStatement A.comparison R := by
  constructor
  · rintro ⟨b, hb, h⟩
    have he : clozelSign (n+1) ≠ 0 := by unfold clozelSign; exact pow_ne_zero _ (by norm_num)
    let a : ℂˣ := Units.mk0 (clozelSign (n+1) / (b : ℂ)) (div_ne_zero he b.ne_zero)
    exact ⟨a, b, h, hb, div_mul_cancel₀ (clozelSign (n+1)) b.ne_zero⟩
  · rintro ⟨a, b, ha, hb, he⟩
    refine ⟨b, hb, fun v => ?_⟩
    have he' : (a : ℂ) = clozelSign (n+1) / (b : ℂ) := (eq_div_iff b.ne_zero).mpr he
    rw [← he']
    exact ha v

attribute [local instance] Packet.nonempty glMeasurable unitaryMeasurable

/-- Character density inputs, before transporting the stable density along the norm. -/
structure RegularComparison (A : ClozelExtension L) (P : Packet.{u,v,r,s} d D.target belongs) where
  twisted : (L.V ≃ₗ[ℂ] L.V) → ComplexGL (n+1) → ℂ
  ordinary : P.Occ → groupU (n+1) → ℂ
  regular : ClozelRegularIdentity d A.minimal twisted ordinary
  stable : StableValues (fun γ => ∑ i, ordinary i γ)
  traceGL : ∀ f, Integrable (fun δ => D.source.fn f δ * twisted A.minimal.A δ) D.source.measure ∧
    L.integrated.trace A.bounded f = ∫ δ, D.source.fn f δ * twisted A.minimal.A δ ∂D.source.measure
  traceU : ∀ i h, Integrable (fun γ => D.target.fn h γ * ordinary i γ) D.target.measure ∧
    (P.integrated i).trace 1 h = ∫ γ, D.target.fn h γ * ordinary i γ ∂D.target.measure

namespace RegularComparison
variable {A : ClozelExtension L} {P : Packet.{u,v,r,s} d D.target belongs}

/-- Use the norm chosen for geometric transfer, with no pointwise equality of selectors. -/
theorem normDensity (H : RegularComparison A P) (R : NormTransfer D) :
    A.comparison.HasNormDensity R.norm (fun γ => ∑ i, H.ordinary i γ) := by
  intro f
  constructor
  · apply ((H.traceGL f).1.const_mul (clozelSign (n+1))).congr
    filter_upwards [R.norm_ae] with δ hδ
    rw [(H.regular.2 δ hδ.1).2 _ hδ.2, mul_left_comm, ← mul_assoc (clozelSign (n+1)),
      clozelSign_square, one_mul]
  · change L.integrated.trace A.bounded f = clozelSign (n+1) * _
    rw [(H.traceGL f).2, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [R.norm_ae] with δ hδ
    rw [(H.regular.2 δ hδ.1).2 _ hδ.2, mul_left_comm]

theorem packetDensity (H : RegularComparison A P) :
    P.HasDensity (fun γ => ∑ i, H.ordinary i γ) := by
  intro h
  constructor
  · simp only [Finset.mul_sum]
    exact integrable_finsetSum _ (fun i _ => (H.traceU i h).1)
  · simp only [Packet.sum, LinearMap.sum_apply, Finset.mul_sum,
      integral_finsetSum _ (fun i _ => (H.traceU i h).1), fun i => (H.traceU i h).2]

theorem integrated (H : RegularComparison A P) (R : NormTransfer D) :
    IntegratedComparison A.comparison R P :=
  integrated_of_densities H.stable (H.normDensity R) H.packetDensity

/-- Specialization using the general conditional reduction as an explicit input. -/
theorem apply_reduction (H : RegularComparison A P) (R : NormTransfer D)
    (reduce : NormalizationReductionStatement.{u,v,w,t,r,s})
    (scalar : ClozelScalarStatement A R) {S : Y.Q →ₗ[ℂ] ℂ} (stableSum : P.IsStableSum S) :
    (D.pair L S).twisted = (D.pair L S).stable ∧ StandardCharacterStatement D L P :=
  reduce n d ψ X Y D belongs P L A.comparison R S stableSum (H.integrated R)
    ((clozelScalar_iff A R).mp scalar)

end RegularComparison

end Langlands.Endoscopy.Real.Unitary

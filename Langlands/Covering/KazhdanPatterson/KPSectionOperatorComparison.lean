import Langlands.Covering.KazhdanPatterson.KPSectionOperatorExpansion

/-! # Comparing compact operator traces and recovering an isolated orbital relation -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory QuotientIntegration BaseChange JacquetLanglands
open TraceFormula Global GroupScheme
open NormalizedTwoCocycle.Extension (inl)
open GeneralLinear (scalar determinant)
attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

variable {K : Type} [Field K] [NumberField K] {r n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ r c)
set_option quotPrecheck false
local notation "G" => AdelicGL K r
local notation "H" => AdelicGL.determinantNormOne K r
local notation "Δ" => adelicDeterminantNormOneRational K r
local notation "R" => kpTraceNormOneEmbedding K r
local notation "D" => C.datum
local notation "σ" => C.rationalLift
local notation "M" => (D).cocycle.Extension ⧸ kpSplitCentreLift D
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift D)
local notation "Γ" => kpSplitCentreRationalSubgroup D σ
local notation "hσ" => WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c C.hc C.ρ C.hJ
  C.s C.hs C.hcoeff C.hTor
local notation "X" => RationalGL K r

/-- The linear and projected cover integrals in a common normalization at a root
of a regular elliptic power. -/
def KPSectionOrbitRelation (hr : 0 < r) [MeasurableSpace H] [BorelSpace H] (ν : Measure H)
  (F : H → ℂ) (U : M → ℂ) (d : ℂ) (x : X) (hx : IsRegularElliptic (x ^ n)) : Prop :=
  letI := C.topology
  letI := C.group
  ∀ b : TwistedGeometricMeasures Δ (MonoidHom.id _) (R x) ν,
    (∫ z, twistedOrbitFunction (MonoidHom.id _) (R x) F z ∂b.orbital) =
      d * (∫ z, kpTraceProjectedOrbit D σ hσ hr.ne' C.levels C.proj 1 x hx.1
        (kpTrace_good_power C hx.1) U z ∂b.orbital)

namespace KPSectionOperatorExpansion

variable {C} {hr : 0 < r} [MeasurableSpace (AdelicGL.determinantNormOne K r)]
  [BorelSpace (AdelicGL.determinantNormOne K r)] {ν : Measure (AdelicGL.determinantNormOne K r)}
  {F : AdelicGL.determinantNormOne K r → ℂ} {U : C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum → ℂ}
  [LocallyCompactSpace (AdelicGL.determinantNormOne K r)]
  [SecondCountableTopology (AdelicGL.determinantNormOne K r)] [T2Space (AdelicGL.determinantNormOne K r)]
  [ν.IsHaarMeasure] [ν.IsMulRightInvariant] {l t : ℂ}
  (h : KPSectionOperatorExpansion C hr ν F U l t)
include h

set_option maxHeartbeats 800000 in
/-- Sum the orbital relations. Each power class has exactly `n` root classes. -/
theorem compare (d : ℂ) (hrel : ∀ (x : X) (hx : IsRegularElliptic (x ^ n)),
    KPSectionOrbitRelation C hr ν F U d x hx) : l = ((n : ℂ) * d) * t := by
  let := C.topology
  let := C.group
  obtain ⟨v, u, hv, hterm⟩ := h
  apply hv.compare hζ d
  intro x hx
  obtain ⟨b⟩ := kpTrace_linear_measures ν x (kpTrace_elliptic_of_power x hx).1
  erw [(hterm x hx b).1, (hterm x hx b).2, kpTrace_term_eq_integral, kpTraceWeightedMeasure,
    integral_smul_nnreal_measure, integral_smul_nnreal_measure, hrel x hx b]
  rw [mul_smul_comm]

set_option maxHeartbeats 1400000 in
/-- Recover the orbital relation when both integrals vanish away from the
specified power class and the weighted linear terms agree above that class. -/
theorem isolate (d : ℂ) (ht : l = ((n : ℂ) * d) * t) (x : X)
    (hx : IsRegularElliptic (x ^ n)) :
    letI := C.topology
    letI := C.group
    (∀ (y : X) (hy : IsRegularElliptic (y ^ n)), ¬ IsConj (y ^ n) (x ^ n) →
      ∀ b : TwistedGeometricMeasures Δ (MonoidHom.id _) (R y) ν,
        (∫ z, twistedOrbitFunction (MonoidHom.id _) (R y) F z ∂b.orbital) = 0 ∧
        (∫ z, kpTraceProjectedOrbit D σ hσ hr.ne' C.levels C.proj 1 y hy.1
          (kpTrace_good_power C hy.1) U z ∂b.orbital) = 0) →
    (∀ y : X, IsRegularElliptic (y ^ n) → IsConj (y ^ n) (x ^ n) →
      ∀ (b : TwistedGeometricMeasures Δ (MonoidHom.id _) (R y) ν)
        (a : TwistedGeometricMeasures Δ (MonoidHom.id _) (R x) ν), b.term F = a.term F) →
    KPSectionOrbitRelation C hr ν F U d x hx := by
  let := C.topology
  let := C.group
  intro hzero heq a
  obtain ⟨v, u, hv, hterm⟩ := h
  let Y : kpTracePowerClasses K n r := ⟨_, x, hx, rfl⟩
  have vanish (y : X) (hy : IsRegularElliptic (y ^ n)) (hne : ¬ IsConj (y ^ n) (x ^ n)) :
      v (ConjClasses.mk y) = 0 ∧ u (ConjClasses.mk (y ^ n)) = 0 := by
    obtain ⟨b⟩ := kpTrace_linear_measures ν y (kpTrace_elliptic_of_power y hy).1
    obtain ⟨h₁, h₂⟩ := hzero y hy hne b
    erw [(hterm y hy b).1, (hterm y hy b).2, kpTrace_term_eq_integral, kpTraceWeightedMeasure,
      integral_smul_nnreal_measure, integral_smul_nnreal_measure, h₁, h₂, smul_zero]
    exact ⟨rfl, rfl⟩
  have he : a.term F = d * u (ConjClasses.mk (x ^ n)) := by
    apply hv.isolate hζ d ht Y
    · intro Z hZ j
      obtain ⟨y, hj, hp, hy⟩ := kpTraceRoots.exists_rep Z j
      rw [← hj]
      exact (vanish y hy fun e => hZ (Subtype.ext
        (hp.symm.trans (ConjClasses.mk_eq_mk_iff_isConj.mpr e)))).1
    · intro Z hZ
      obtain ⟨y, hy, hp⟩ := Z.property
      rw [← hp]
      exact (vanish y hy fun e => hZ (Subtype.ext
        (hp.symm.trans (ConjClasses.mk_eq_mk_iff_isConj.mpr e)))).2
    · intro j
      obtain ⟨y, hj, hp, hy⟩ := kpTraceRoots.exists_rep Y j
      obtain ⟨b⟩ := kpTrace_linear_measures ν y (kpTrace_elliptic_of_power y hy).1
      rw [← hj, (hterm y hy b).1]
      exact heq y hy (ConjClasses.mk_eq_mk_iff_isConj.mp hp) b a
  have hx' := kpTrace_elliptic_of_power x hx
  let : CompactSpace (LeftQuotient ((Δ).subgroupOf (twistedCentralizer (MonoidHom.id _) (R x)))) :=
    adelicRegularCentralizerCompactQuotient K r x hx'.2 hx'.1
  let := a.rational_compatible.regular
  have hn : ((a.rational Set.univ).toReal : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (ENNReal.toReal_ne_zero.mpr ⟨Measure.measure_univ_ne_zero.mpr a.rational_compatible.nonzero,
      isCompact_univ.measure_lt_top.ne⟩)
  erw [(hterm x hx a).2, kpTrace_term_eq_integral, kpTraceWeightedMeasure,
    integral_smul_nnreal_measure, integral_smul_nnreal_measure, NNReal.smul_def, NNReal.smul_def,
    Complex.real_smul, Complex.real_smul, mul_left_comm d] at he
  exact mul_left_cancel₀ hn he

end KPSectionOperatorExpansion
end Langlands.KazhdanPatterson

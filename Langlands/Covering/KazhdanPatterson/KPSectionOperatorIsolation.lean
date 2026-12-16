import Langlands.Covering.KazhdanPatterson.KPSectionOperatorComparison

/-! # Extracting the orbital relation by pointwise isolation -/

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

set_option maxHeartbeats 800000 in
/-- Multiplication by rational scalar roots of unity accounts for the whole
fiber over a regular elliptic power. Scalar invariance of the linear test
therefore makes the weighted linear terms constant on the fiber. -/
theorem kpSection_term_eq_of_power [LocallyCompactSpace H] [SecondCountableTopology H] [T2Space H]
    [MeasurableSpace H] [BorelSpace H] {ν : Measure H} [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
    (hζ : (primitiveRoots n K).Nonempty) {F : H → ℂ}
    (hF : ∀ (a : rootsOfUnity n K) (g : H), F (R (scalar a.val) * g) = F g)
    {x y : X} (hx : IsRegularElliptic (x ^ n)) (hy : IsConj (y ^ n) (x ^ n))
    (b : TwistedGeometricMeasures Δ (MonoidHom.id _) (R y) ν)
    (e : TwistedGeometricMeasures Δ (MonoidHom.id _) (R x) ν) : b.term F = e.term F := by
  let := kpTraceNormOneRational_discrete K r
  obtain ⟨a, ha⟩ := rootScalarClass_surjective hζ x hx ⟨_, y, rfl, hy⟩
  have eq : ConjClasses.mk (scalar a.val * x) = ConjClasses.mk y := congrArg Subtype.val ha
  have hr : IsRegularElliptic ((scalar a.val * x) ^ n) := by
    have hc : Commute (scalar a.val) x := Matrix.GeneralLinearGroup.scalar_commute _ _
    rw [hc.mul_pow, ← map_pow, (mem_rootsOfUnity ..).mp a.property, map_one, one_mul]
    exact hx
  obtain ⟨b'⟩ := kpTrace_linear_measures ν _ (kpTrace_elliptic_of_power _ hr).1
  have he := kpTrace_elliptic_of_power x hx
  let : CompactSpace (LeftQuotient ((Δ).subgroupOf (twistedCentralizer (MonoidHom.id _) (R x)))) :=
    adelicRegularCentralizerCompactQuotient K r x he.2 he.1
  have heq := (kpTrace_class_eq_iff kpTraceNormOneEmbedding_injective kpTraceNormOneEmbedding_range
    y (scalar a.val * x)).mp eq.symm
  rw [b.term_eq_of_rationalConjugate b' heq F, kpTrace_term_central_mul
    (kpTraceNormOneEmbedding_center a.val) (map_mul R _ _) b' e F, kpTrace_term_eq_integral]
  unfold kpTraceTranslatedOrbital
  rw [show (fun g => F (R (scalar a.val) * g)) = F from funext (hF a)]

/-- Isolation of a regular elliptic power by support on rational orbits and
invariance of the linear test under the rational scalar roots of unity. -/
def KPSectionIsolatedPair (F : H → ℂ) (U : M → ℂ) (x : X) : Prop :=
  (∀ (a : rootsOfUnity n K) (g : H), F (R (scalar a.val) * g) = F g) ∧
  (∀ y : X, IsRegularElliptic (y ^ n) → (∃ g : H, F (g⁻¹ * R y * g) ≠ 0) →
    IsConj (y ^ n) (x ^ n)) ∧
  (∀ y : X, IsRegularElliptic (y ^ n) → (∃ g : M, U (g⁻¹ * q (σ (y ^ n)) * g) ≠ 0) →
    IsConj (y ^ n) (x ^ n))

variable {C}

set_option maxHeartbeats 1100000 in
/-- Under pointwise isolation, the trace equality gives the common orbital
relation at the chosen root. -/
theorem KPSectionOperatorExpansion.isolate_of_support
    {hr : 0 < r} [LocallyCompactSpace H] [SecondCountableTopology H] [T2Space H]
    [MeasurableSpace H] [BorelSpace H] {ν : Measure H} [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
    {F : H → ℂ} {U : M → ℂ} {l t d : ℂ} (h : KPSectionOperatorExpansion C hr ν F U l t)
    (ht : l = ((n : ℂ) * d) * t) {x : X} (hx : IsRegularElliptic (x ^ n))
    (hi : KPSectionIsolatedPair C F U x) : KPSectionOrbitRelation C hr ν F U d x hx := by
  let := C.topology
  let := C.group
  refine h.isolate d ht x hx ?_ (fun _ _ e => kpSection_term_eq_of_power hζ hi.1 hx e)
  intro y hy hn b
  have hF : twistedOrbitFunction (MonoidHom.id _) (R y) F = 0 := by
    funext z
    induction z using Quotient.inductionOn with
    | h g =>
      rw [twistedOrbitFunction_mk, MonoidHom.id_apply]
      exact Classical.byContradiction fun hne => hn (hi.2.1 y hy ⟨g, hne⟩)
  let := (D).adelicTopology
  have hU : twistedOrbitFunction (MonoidHom.id _) (q (σ (scalar 1 * y ^ n))) U = 0 := by
    funext z
    induction z using Quotient.inductionOn with
    | h g =>
      rw [twistedOrbitFunction_mk, MonoidHom.id_apply, map_one, one_mul]
      exact Classical.byContradiction fun hne => hn (hi.2.2 y hy ⟨g, hne⟩)
  have hp : kpTraceProjectedOrbit D σ hσ hr.ne' C.levels C.proj 1 y hy.1
      (kpTrace_good_power C hy.1) U = 0 := by
    unfold kpTraceProjectedOrbit
    rw [hU]
    rfl
  rw [hF, hp]
  exact ⟨integral_zero _ _, integral_zero _ _⟩

end Langlands.KazhdanPatterson

import Langlands.Representation.Shahidi.LeviLocalCoefficient
import Langlands.Representation.Shahidi.LeviJacquetTruncation
import Langlands.Representation.RankinSelberg.RationalEvaluation

/-!
# Testing the rational Levi local coefficient

One test with a nonzero source value at each parameter on a right real
ray suffices to identify the rational coefficient. The tests can vary
with the parameter.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shahidi

open GeneralLinear HarmonicAnalysis MeasureTheory RankinSelberg RationalEvaluation

universe uF uH uV

variable {F : Type uF} [Field F] [TopologicalSpace F] [MeasurableSpace F]
  {H : Type uH} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {V : Type uV} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ H V}
  {m n : ℕ} {ψ : UnitaryAdditiveCharacter F} {ℓ ℓ' : V →ₗ[ℂ] ℂ}
  {μ μJ : Measure (Matrix (Fin (n + 1)) (Fin (m + 1)) F)}
  {μJ' : Measure (Matrix (Fin (m + 1)) (Fin (n + 1)) F)}
  {q : ℕ} {S : ℂ → Set (GeneralLinear (m + 1 + (n + 1)) F → V)}

/-- Identify an existing rational local coefficient from evaluations on
individual nonvanishing sections, with the denominators defined on a right
real ray. -/
theorem IsLeviLocalCoefficient.eq_of_tests
    (hcofinal : ∀ K : OpenSubgroup H, ∃ L : OpenSubgroup H, IsCompact (L : Set H) ∧ L ≤ K)
    (hρ : IsSmooth ρ)
    (hsource : HasCommonAdmissibleTruncations
      (upperUnipotent (n + 1) F × upperUnipotent (m + 1) F) (Matrix (Fin (n + 1)) (Fin (m + 1)) F))
    (htarget : HasCommonAdmissibleTruncations
      (upperUnipotent (m + 1) F × upperUnipotent (n + 1) F) (Matrix (Fin (m + 1)) (Fin (n + 1)) F))
    (hq : 1 < q) {C G : RatFunc ℂ}
    (hC : IsLeviLocalCoefficient m n ψ ρ ℓ ℓ' μ μJ μJ' q S C)
    (hG : ∃ b : ℝ, ∀ t : ℝ, b < t →
      G.denom.eval (spectralPoint q t) ≠ 0 ∧
      ∃ f ∈ S t, ∃ z, HasLeviJacquetIntegral m n ψ ℓ μJ f z ∧ z ≠ 0 ∧
        SatisfiesLeviLocalCoefficientEquation m n ψ ρ ℓ ℓ' μ μJ μJ' f
          (RatFunc.eval (RingHom.id ℂ) (spectralPoint q t) G)) : C = G := by
  obtain ⟨a, ha⟩ := hC
  obtain ⟨b, hb⟩ := hG
  have ha' (t : ℝ) (ht : t ∈ Set.Ioi (max a b)) : a < (t : ℂ).re := by
    rw [Complex.ofReal_re]
    exact (le_max_left a b).trans_lt ht
  have hb' (t : ℝ) (ht : t ∈ Set.Ioi (max a b)) : b < t :=
    (le_max_right a b).trans_lt ht
  apply rationalFunction_eq_of_infinite_eval_eq C G
    ((fun t : ℝ => spectralPoint q t) '' Set.Ioi (max a b))
    (infinite_spectralPoints_on_right hq (max a b))
  · rintro _ ⟨t, ht, rfl⟩
    exact (ha _ (ha' t ht)).1
  · rintro _ ⟨t, ht, rfl⟩
    exact (hb t (hb' t ht)).1
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨_, f, hf, z, hz, hz₀, hg⟩ := hb t (hb' t ht)
    obtain ⟨_, A, x, y, hA, hx, hy, he⟩ := (ha _ (ha' t ht)).2.2 f hf
    obtain ⟨_, A', x', y', hA', hx', hy', he'⟩ := hg
    obtain rfl := hA.unique hcofinal hρ hA'
    obtain rfl := HasActionStableIntegral.unique hsource hx hz
    obtain rfl := HasActionStableIntegral.unique hsource hx' hx
    obtain rfl := HasActionStableIntegral.unique htarget hy' hy
    exact inv_inj.mp (mul_right_cancel₀ hz₀ (he.symm.trans he'))

end Langlands.Shahidi

namespace Langlands.Shahidi

open GeneralLinear Whittaker HarmonicAnalysis MeasureTheory RankinSelberg

universe uF uV

private theorem denom_ne_zero_on_real_ray {q : ℕ} (hq : 1 < q) (G : RatFunc ℂ) :
    ∃ b : ℝ, ∀ t : ℝ, b < t → G.denom.eval (spectralPoint q t) ≠ 0 := by
  classical
  let bad := {t : ℝ | spectralPoint q t ∈ (G.denom.roots.toFinset : Set ℂ)}
  have hbad : bad.Finite :=
    G.denom.roots.toFinset.finite_toSet.preimage (spectralPoint_ofReal_injective hq).injOn
  obtain ⟨b, hb⟩ := hbad.bddAbove
  refine ⟨b, fun t ht hz => not_le_of_gt ht (hb ?_)⟩
  exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (RatFunc.denom_ne_zero G)).mpr hz)

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local notation "T" => F.canonicalTopologicalData
local instance testComparisonTopology : TopologicalSpace F.Carrier := (T).topology
local instance testComparisonValuativeRel : ValuativeRel F.Carrier := (T).valuativeRel
local instance testComparisonLocalField : IsNonarchimedeanLocalField F.Carrier := (T).localField
local instance testComparisonMeasurableSpace : MeasurableSpace F.Carrier := borel _
local instance testComparisonBorelSpace : BorelSpace F.Carrier := ⟨rfl⟩

variable {m n : ℕ} {V₁ V₂ : Type uV} [AddCommGroup V₁] [Module ℂ V₁]
  [AddCommGroup V₂] [Module ℂ V₂]
  {π₁ : Representation ℂ (GeneralLinear (m + 1) F.Carrier) V₁}
  {π₂ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) V₂}
  {ψ : UnitaryAdditiveCharacter F.Carrier}
  {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}
  {ω : F.Carrierˣ →* ℂˣ}
  {μ μJ : Measure (Matrix (Fin (n + 1)) (Fin (m + 1)) F.Carrier)}
  {μJ' : Measure (Matrix (Fin (m + 1)) (Fin (n + 1)) F.Carrier)}

/-- On a right real ray, the proposed rational scalar satisfies the
local-coefficient equation on some section of source Jacquet value one. -/
def HasNormalizedLeviCoefficientTests
    (ℓ₁ : glFunctionals ψ m π₁) (ℓ₂ : glFunctionals ψ n π₂)
    (μ μJ : Measure (Matrix (Fin (n + 1)) (Fin (m + 1)) F.Carrier))
    (μJ' : Measure (Matrix (Fin (m + 1)) (Fin (n + 1)) F.Carrier)) (R : RatFunc ℂ) : Prop :=
  ∃ b : ℝ, ∀ t : ℝ, b < t →
    ∃ f ∈ (T).shahidiSourceFunctions π₁ π₂ (t : ℂ),
      HasLeviJacquetIntegral m n ψ (pairFunctional ℓ₁.val ℓ₂.val) μJ f 1 ∧
      SatisfiesLeviLocalCoefficientEquation m n ψ
        (pairRepresentation (Nat.succ_pos m) (Nat.succ_pos n) π₁ π₂)
        (pairFunctional ℓ₁.val ℓ₂.val) (pairFunctional ℓ₁.val ℓ₂.val) μ μJ μJ' f
        (RatFunc.eval (RingHom.id ℂ) (spectralPoint (T).residueCardinality t) R)

set_option maxHeartbeats 900000 in
/-- For the p-adic comparison it suffices to compute (0.3) on one section
of source value one at each point of a right real ray, for one choice of
nonzero inducing Whittaker forms. -/
theorem isLeviLocalCoefficientGammaComparison_of_tests
    (hπ₁ : IsSmooth π₁) (hπ₂ : IsSmooth π₂) {C G : RatFunc ℂ}
    (hC : (T).IsLeviShahidiLocalCoefficient π₁ π₂ ψ μ μJ μJ' C)
    (hG : letI := (T).generalLinearTopologicalGroup (n + 1);
      IsPadicSymmetricGammaFactor F ψ ν.val π₁ (smoothContragredient π₂) G)
    (ℓ₁ : glFunctionals ψ m π₁) (ℓ₂ : glFunctionals ψ n π₂)
    (hℓ₁ : ℓ₁.val ≠ 0) (hℓ₂ : ℓ₂.val ≠ 0)
    (h : HasNormalizedLeviCoefficientTests F ℓ₁ ℓ₂ μ μJ μJ' (((ω (-1) : ℂˣ) : ℂ) ^ (m + 1) • G)) :
    IsLeviLocalCoefficientGammaComparison F ψ ν π₁ π₂ ω μ μJ μJ' := by
  let D := twoBlockShape m n
  let := (T).leviTopologicalGroup D
  obtain ⟨a, ha⟩ := h
  let R : RatFunc ℂ := ((ω (-1) : ℂˣ) : ℂ) ^ (m + 1) • G
  have hq := (T).residueCardinality_gt_one
  obtain ⟨b, hb⟩ := denom_ne_zero_on_real_ray hq R
  have hc := hC.2 ℓ₁.val ℓ₁.property ℓ₂.val ℓ₂.property hℓ₁ hℓ₂
  refine ⟨C, G, hC, hG, ?_⟩
  exact IsLeviLocalCoefficient.eq_of_tests ((T).leviCompactOpenCofinal D)
    (isSmooth_pairRepresentation _ _ hπ₁ hπ₂)
    (leviJacquet_commonAdmissibleTruncations F (n + 1) (m + 1))
    (leviJacquet_commonAdmissibleTruncations F (m + 1) (n + 1)) hq hc
    ⟨max a b, fun t ht => by
      obtain ⟨f, hf, hz, he⟩ := ha t ((le_max_left a b).trans_lt ht)
      exact ⟨hb t ((le_max_right a b).trans_lt ht), f, hf, 1, hz, one_ne_zero, he⟩⟩

end Langlands.Shahidi

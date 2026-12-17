import Langlands.Endoscopy.GenericIntertwining.BlockLimit
import Langlands.Endoscopy.GenericIntertwining.TwoBlockFamily

/-! # Rational normalization on a dominant line of GL parameters -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.BlockLine

open Filter GeneralLinear NormalizedIntertwining RankinSelberg ProductLeviChamber
open HarmonicAnalysis _root_.Polynomial
open scoped _root_.Topology

universe u v

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
local instance : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology

variable {N : ℕ} {B : BlockShape N} {m : ℕ}

/-- Strict positivity on the roots that enter the integral. -/
def Positive (w : Equiv.Perm (Fin m)) (d : Fin m → ℂ) : Prop :=
  ∀ a ∈ permutationInversions m w, 0 < (d a.1 - d a.2).re

theorem Positive.distinct {w : Equiv.Perm (Fin m)} {d : Fin m → ℂ} (hd : Positive w d) :
    ∀ a ∈ permutationInversions m w, d a.1 ≠ d a.2 := by
  intro a ha he
  have hp := hd a ha
  rw [he, sub_self, Complex.zero_re] at hp
  exact lt_irrefl _ hp

/-- The line enters the absolute convergence chamber for all sufficiently
large positive real parameters. -/
theorem Positive.eventually {w : Equiv.Perm (Fin m)} {d : Fin m → ℂ} (hd : Positive w d)
    (c : ℝ) : ∀ᶠ t : ℝ in atTop, ∀ a ∈ permutationInversions m w,
      c < (parameter d t a.1 - parameter d t a.2).re := by
  refine (Filter.eventually_all_finset _).mpr fun a ha => ?_
  filter_upwards [eventually_gt_atTop (c / (d a.1 - d a.2).re)] with t ht
  rw [parameter, parameter, ← sub_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]
  exact (div_lt_iff₀' (hd a ha)).mp ht

/-- The two parabolically induced models are indexed by the original and
permuted block data. -/
abbrev Family (w : Equiv.Perm (Fin B.length))
    (π : Blocks.{u,max u v} F.canonicalTopologicalData B) :=
  RationalFamily π (permutedBlocks w π) id (permutedParameter w)

/-- The witnesses of the Library normalized presentation with its regular
value at the origin. -/
structure Presentation (ψ : UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    (w : Equiv.Perm (Fin B.length)) (π : Blocks.{u,max u v} F.canonicalTopologicalData B)
    (L : Fin B.length → Fin B.length → ℂ[X]) (e : Fin B.length → Fin B.length → ℂˣ × ℤ)
    (J R : Family w π) : Prop where
  factors : IsInversionPairFactors.{u,v} F ψ ν w π L e
  integral : IsSelfDualUnnormalizedPresentation.{u,v} F ψ ν w π J
  cleared : ∀ s : Fin B.length → ℂ,
    (normalizingNumerator F.canonicalTopologicalData w L s * J.denAt s) • R.num s =
      (R.denAt s * normalizingDenominator F.canonicalTopologicalData w L e s) • J.num s
  regular : R.IsRegularAt 0

variable {ψ : UnitaryAdditiveCharacter F.Carrier}
    {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}
    {π : Blocks.{u,max u v} F.canonicalTopologicalData B}
    {w : Equiv.Perm (Fin B.length)} {d : Fin B.length → ℂ}
    {L : Fin B.length → Fin B.length → ℂ[X]} {e : Fin B.length → Fin B.length → ℂˣ × ℤ}
    {J R : Family w π}

theorem Presentation.normalized (h : Presentation.{u,v} ψ ν w π L e J R) :
    IsNormalizedPresentation.{u,v} F ψ ν w π R :=
  ⟨L, e, J, h.factors, h.integral, h.cleared⟩

theorem Presentation.value (h : Presentation.{u,v} ψ ν w π L e J R) :
    IsNormalizedValue.{u,v} F ψ ν w π 0 (R.value 0) :=
  TwoBlock.normalized_value h.normalized h.regular

theorem regular_germ (P : Family w π) (hP : ∃ z, P.IsRegularAt (parameter d z)) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), P.IsRegularAt (parameter d z) := by
  have hl : Differentiable ℂ (parameter d) := by
    exact differentiable_pi.mpr fun i => (differentiable_const _).mul differentiable_id
  have ha : AnalyticOnNhd ℂ P.denAt Set.univ := analyticOnNhd_regularEval _ _
  let D : LocalFactor.ReciprocalEntire := {
    denominator := fun z => P.denAt (parameter d z)
    entire := fun z => (ha _ (Set.mem_univ _)).differentiableAt.comp z (hl z)
    nonzero := hP }
  exact D.denominator_eventually_ne_zero 0

private theorem clear_value {V : Type*} [AddCommGroup V] [Module ℂ V] {a b c d : ℂ}
    {x y : V} (h : (a * c) • y = (d * b) • x) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    c⁻¹ • x = (a / b) • (d⁻¹ • y) := by
  calc
    _ = (c⁻¹ * (d * b)⁻¹) • ((d * b) • x) := by
      rw [smul_smul, mul_assoc, inv_mul_cancel₀ (mul_ne_zero hd hb), mul_one]
    _ = _ := by
      rw [← h, smul_smul, smul_smul]
      congr 1
      field_simp

/-- Away from the origin the unshifted factors do not vanish on a sufficiently
small deleted neighborhood. No value of the denominator at zero is needed. -/
theorem denominator_ne_zero (hd : Positive w d)
    (hπ : ∀ i, (π i).representation.IsIrreducible ∧
      F.canonicalTopologicalData.IsTempered (π i).representation)
    (hL : IsInversionPairFactors.{u,v} F ψ ν w π L e) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      normalizingDenominator F.canonicalTopologicalData w L e (parameter d z) ≠ 0 := by
  obtain ⟨P, h⟩ := PairTable.exists_of_tempered.{u,v} ν (π := π) hπ
  have hq := F.canonicalTopologicalData.residueCardinality_gt_one
  have hpos : (0 : ℝ) < F.canonicalTopologicalData.residueCardinality := by
    exact_mod_cast (show 0 < F.canonicalTopologicalData.residueCardinality by omega)
  unfold normalizingDenominator
  simp only [Finset.prod_ne_zero_iff]
  refine (Filter.eventually_all_finset _).mpr fun a ha => ?_
  have hp : L a.1 a.2 ≠ 0 := by
    rw [(hL a ha).1.unique (h.pair a.1 a.2)]
    exact fun h0 => h.shifted a.1 a.2 (by simp [TwoBlock.reciprocal, h0])
  have ht := difference_tendsto d a (hd.distinct a ha)
  filter_upwards [ht.eventually (polynomial_spectralPoint_eventually_ne_zero _ hq _ hp 0)]
    with z hz
  exact mul_ne_zero hz (epsilonMonomial_ne_zero _ hpos _ _ _)

/-- The cleared identity of rational families yields the normalization
with the actual inversion product on a punctured neighborhood. -/
theorem Presentation.normalization (h : Presentation.{u,v} ψ ν w π L e J R)
    (hd : Positive w d)
    (hπ : ∀ i, (π i).representation.IsIrreducible ∧
      F.canonicalTopologicalData.IsTempered (π i).representation) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), J.value (parameter d z) =
      normalizer F w d L e z • R.value (parameter d z) := by
  obtain ⟨c, hc⟩ := h.integral
  obtain ⟨t, ht⟩ := (hd.eventually c).exists
  have hj := regular_germ (d := d) J ⟨t, (hc _ ht).1⟩
  have h0 : parameter d 0 = 0 := funext fun i => mul_zero (d i)
  have hr := regular_germ (d := d) R ⟨0, h0.symm ▸ h.regular⟩
  filter_upwards [hj, hr, denominator_ne_zero hd hπ h.factors] with z hJ hR hz
  exact clear_value (h.cleared (parameter d z)) hz hJ hR

end Langlands.Endoscopy.GenericIntertwining.BlockLine

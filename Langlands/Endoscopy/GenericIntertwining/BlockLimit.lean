import Langlands.Endoscopy.GenericIntertwining.BlockProduct

/-! # The normalizing factor and local coefficient on a line of GL parameters -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.BlockLine

open Filter GeneralLinear NormalizedIntertwining RankinSelberg HarmonicAnalysis _root_.Polynomial
open TwoBlock (reciprocal)
open scoped _root_.Topology

universe u v

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {m : ℕ}
    (w : Equiv.Perm (Fin m)) (d : Fin m → ℂ) (L D : Fin m → Fin m → ℂ[X])
    (e : Fin m → Fin m → ℂˣ × ℤ)

/-- The parameter on a line through zero. -/
def parameter (z : ℂ) (i : Fin m) : ℂ := d i * z

/-- The root parameter for the ordered pair. -/
def difference (a : Fin m × Fin m) (z : ℂ) : ℂ :=
  parameter d z a.1 - parameter d z a.2

/-- The unnormalized-to-normalized scalar on the line. -/
def normalizer (z : ℂ) : ℂ :=
  normalizingNumerator F.canonicalTopologicalData w L (parameter d z) /
    normalizingDenominator F.canonicalTopologicalData w L e (parameter d z)

/-- The Rankin–Selberg expression attached to one inversion on the line. -/
def coefficient (a : Fin m × Fin m) : ℂ → ℂ :=
  polynomialGammaExpression F.canonicalTopologicalData.residueCardinality
    (e a.1 a.2).1 (e a.1 a.2).2 (L a.1 a.2) (D a.1 a.2) ∘ difference d a

/-- The normalizer of one two-block exchange at its root parameter. -/
def factor (a : Fin m × Fin m) : ℂ → ℂ :=
  TwoBlock.normalizer F (fun _ _ => L a.1 a.2) (fun _ _ => e a.1 a.2) ∘ difference d a

theorem normalizer_eq (z : ℂ) :
    normalizer F w d L e z = ∏ a ∈ permutationInversions m w, factor F d L e a z := by
  unfold normalizer normalizingNumerator normalizingDenominator
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro a _
  rw [factor, Function.comp_apply, TwoBlock.normalizer_eq, difference, ← add_sub_assoc]

theorem coefficient_meromorphic (a : Fin m × Fin m) (S : Set ℂ) :
    MeromorphicOn (coefficient F d L D e a) S := by
  intro z _
  apply (meromorphicAt_polynomialGammaExpression _ F.canonicalTopologicalData.residueCardinality_gt_one
    _ _ _ _ _).comp_analyticAt
  exact (analyticAt_const.mul analyticAt_id).sub (analyticAt_const.mul analyticAt_id)

/-- Distinct slopes on an inversion prevent the use of a singular value at
zero when pulling back a punctured germ. -/
theorem difference_tendsto (a : Fin m × Fin m) (ha : d a.1 ≠ d a.2) :
    Tendsto (difference d a) (𝓝[≠] 0) (𝓝[≠] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have h : Continuous (difference d a) := by unfold difference parameter; fun_prop
    simpa [difference, parameter] using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  · filter_upwards [self_mem_nhdsWithin] with z hz
    change d a.1 * z - d a.2 * z ≠ 0
    rw [← sub_mul]
    exact mul_ne_zero (sub_ne_zero.mpr ha) hz

theorem factor_limit (a : Fin m × Fin m) (ha : d a.1 ≠ d a.2)
    (hL : L a.1 a.2 ≠ 0) (hD : reciprocal F (D a.1 a.2) 1 ≠ 0) :
    Tendsto (coefficient F d L D e a * factor F d L e a) (𝓝[≠] 0)
      (𝓝 (blockRatio F L D a)) := by
  let A : Fin 2 → Fin 2 → ℂ[X] := fun _ _ => L a.1 a.2
  let E : Fin 2 → Fin 2 → ℂˣ × ℤ := fun _ _ => e a.1 a.2
  exact (TwoBlock.product_limit F A E (D a.1 a.2) (C := TwoBlock.gamma F A E (D a.1 a.2))
    .rfl hL hD).comp (difference_tendsto d a ha)

variable {F w d L D e}

local instance : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology

/-- The product of the step coefficients in any reduced order times the
full Library normalizer tends to the product of the maximal ratios. -/
theorem product_limit {N : ℕ} {B : BlockShape N}
    {π : Blocks.{u,max u v} F.canonicalTopologicalData B}
    {ψ : UnitaryAdditiveCharacter F.Carrier}
    {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}
    {w : Equiv.Perm (Fin B.length)} {d : Fin B.length → ℂ}
    {L D : Fin B.length → Fin B.length → ℂ[X]} {e : Fin B.length → Fin B.length → ℂˣ × ℤ}
    {l : List (Fin B.length × Fin B.length)} (hl : l.Nodup)
    (hi : l.toFinset = permutationInversions B.length w)
    (hd : ∀ a ∈ permutationInversions B.length w, d a.1 ≠ d a.2)
    (hπ : ∀ i, (π i).representation.IsIrreducible ∧
      F.canonicalTopologicalData.IsTempered (π i).representation)
    (hL : IsInversionPairFactors.{u,v} F ψ ν w π L e)
    (hD : ∀ a ∈ permutationInversions B.length w, IsBlockPairLPolynomial.{u,v} F ψ ν
      (contragredientBlock π a.1) (π a.2) (D a.1 a.2)) :
    Tendsto ((fun z => (l.map (fun a => coefficient F d L D e a z)).prod) *
      normalizer F w d L e) (𝓝[≠] 0)
      (𝓝 (∏ a ∈ permutationInversions B.length w, blockRatio F L D a)) := by
  obtain ⟨P, h⟩ := PairTable.exists_of_tempered.{u,v} ν (π := π) hπ
  have hstep (a) (ha : a ∈ permutationInversions B.length w) :
      Tendsto (coefficient F d L D e a * factor F d L e a) (𝓝[≠] 0)
        (𝓝 (blockRatio F L D a)) := by
    apply factor_limit F d L D e a (hd a ha)
    · rw [(hL a ha).1.unique (h.pair _ _)]
      exact fun h0 => h.shifted a.1 a.2 (by simp [reciprocal, h0])
    · rw [(hD a ha).unique (PairTable.swap (h.pair a.2 a.1))]
      exact h.shifted _ _
  apply (tendsto_finsetProd _ hstep).congr'
  filter_upwards with z
  simp only [Pi.mul_apply, ← List.prod_toFinset _ hl, hi, normalizer_eq, Finset.prod_mul_distrib]

end Langlands.Endoscopy.GenericIntertwining.BlockLine

import Langlands.BaseChange.WeylSphericalTraceReplacement
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-! # Isolating Jacquet exponents with the regular weights of §15 -/

noncomputable section
set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open BaseChange Multiplicative
open scoped Classical

variable {r : ℕ} {I : Type*}

/-- The nonzero terms of the weighted expansions involve only finitely many
characters, all with the same restriction to scalar cocharacters. -/
def HasKPRegularExponentSupport (m : I → WeightCharacter (r + 1) ℂ →₀ ℂ) : Prop :=
  ∃ (s : Finset (WeightCharacter (r + 1) ℂ)) (z : ℤ → ℂ),
    (∀ i, (m i).support ⊆ s) ∧ ∀ χ ∈ s, ∀ t, χ (ofAdd (fun _ => t)) = z t

private theorem regularEval_zero {s : Finset (WeightCharacter (r + 1) ℂ)} {z : ℤ → ℂ}
    (hz : ∀ χ ∈ s, ∀ t, χ (ofAdd (fun _ => t)) = z t)
    (m : WeightCharacter (r + 1) ℂ →₀ ℂ) (hm : m.support ⊆ s)
    (h : ∀ w : StrictWeight (r + 1), w.val (Fin.last r) = 0 →
      strictWeightCharacterEvaluation (r + 1) m w = 0) : m = 0 := by
  apply (linearIndependent_iff.mp (linearIndependent_strictWeightCharacters (R := ℂ) (r + 1)))
  change strictWeightCharacterEvaluation (r + 1) m = 0
  funext w
  let t := w.val (Fin.last r)
  let d : Fin (r + 1) → ℤ := fun _ => t
  let u : StrictWeight (r + 1) := ⟨w.val - d, fun i j hij => by
    simpa only [Pi.sub_apply, d, sub_lt_sub_iff_right] using w.property hij⟩
  have he : u.val + d = w.val := sub_add_cancel _ _
  have hu := h u (sub_self t)
  change strictWeightCharacterEvaluation (r + 1) m w = 0
  rw [← mul_zero (z t), ← hu]
  simp only [strictWeightCharacterEvaluation, Finsupp.linearCombination_apply, Finsupp.sum,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun χ hχ => ?_
  rw [← he, ofAdd_add, map_mul, show χ (ofAdd d) = z t from hz χ (hm hχ) t]
  ac_rfl

/-- In a fixed scalar character, regular tests with last coordinate zero
recover every coefficient of a finite exponent system. This also transfers
convergence of the spectral sums, even with infinite repetition of an exponent. -/
theorem HasKPRegularExponentSupport.hasSum_coefficient
    {m : Option I → WeightCharacter (r + 1) ℂ →₀ ℂ} (hm : HasKPRegularExponentSupport m)
    (h : ∀ w : StrictWeight (r + 1), w.val (Fin.last r) = 0 →
      HasSum (fun i => strictWeightCharacterEvaluation (r + 1) (m (some i)) w)
        (strictWeightCharacterEvaluation (r + 1) (m none) w))
    (χ : WeightCharacter (r + 1) ℂ) : HasSum (fun i => m (some i) χ) (m none χ) := by
  obtain ⟨s, z, hs, hz⟩ := hm
  let P := Finsupp.supported ℂ ℂ (s : Set (WeightCharacter (r + 1) ℂ))
  have : FiniteDimensional ℂ P := by
    unfold P
    rw [Finsupp.supported_eq_span_single]
    exact Module.Finite.span_of_finite ℂ (s.finite_toSet.image _)
  let W := {w : StrictWeight (r + 1) // w.val (Fin.last r) = 0}
  let ev : W → P →ₗ[ℂ] ℂ := fun w => (LinearMap.proj w.val).comp
    ((strictWeightCharacterEvaluation (r + 1)).comp P.subtype)
  let L : P →ₗ[ℂ] ℂ := (Finsupp.lapply χ).comp P.subtype
  have hker : ⨅ w, LinearMap.ker (ev w) ≤ LinearMap.ker L := by
    intro p hp
    have hp0 : p.val = 0 := regularEval_zero hz p.val ((Finsupp.mem_supported ℂ _).mp p.property)
      (fun w hw => LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hp ⟨w, hw⟩))
    exact LinearMap.mem_ker.mpr (by rw [show p = 0 from Subtype.ext hp0, map_zero])
  let a : Option I → P := fun i => ⟨m i, (Finsupp.mem_supported ℂ _).mpr (hs i)⟩
  have result (f : P →ₗ[ℂ] ℂ) (hf : f ∈ Submodule.span ℂ (Set.range ev)) :
      HasSum (fun i => f (a (some i))) (f (a none)) := by
    induction hf using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨w, rfl⟩ := hg
      exact h w.val w.property
    | zero => exact hasSum_zero
    | add f g _ _ hf hg => exact hf.add hg
    | smul c f _ hf => exact hf.mul_left c
  exact result L (FiniteDimensional.mem_span_of_iInf_ker_le_ker hker)

/-- Select a spherical label by its distinguishing Jacquet character. The
common factor in the regular test formula may vary with the weight. -/
theorem hasSum_kpRegular_spherical {S : Type*}
    (M : Option I → JacquetWeightMultiplicities (r + 1)) (a : Option I → ℂ)
    (label : Option I → S) (spherical : Option I → Prop)
    (selected : S → WeightCharacter (r + 1) ℂ) (count : S → ℕ)
    (hd : DetectsSphericalContributors M label spherical selected count)
    (hs : HasKPRegularExponentSupport (fun i => a i • (M i).coefficients))
    (factor : StrictWeight (r + 1) → ℂ) (trace : Option I → StrictWeight (r + 1) → ℂ)
    (hf : ∀ w, factor w ≠ 0) (he : HasElementaryTraceExpansion M factor trace)
    (h : ∀ w : StrictWeight (r + 1), w.val (Fin.last r) = 0 →
      HasSum (fun i => a (some i) * trace (some i) w) (a none * trace none w))
    (s : S) (hc : count s ≠ 0) :
    HasSum (fun i => if spherical (some i) ∧ label (some i) = s then a (some i) else 0)
      (if spherical none ∧ label none = s then a none else 0) := by
  have hcoef := hs.hasSum_coefficient (χ := selected s)
  have heval (w : StrictWeight (r + 1)) (i : Option I) :
      a i * trace i w * (factor w)⁻¹ =
        strictWeightCharacterEvaluation (r + 1) (a i • (M i).coefficients) w := by
    rw [he i w, map_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, mul_comm (factor w),
      mul_assoc, mul_inv_cancel₀ (hf w), mul_one]
  have hsum := hcoef (fun w hw => by simpa only [heval] using (h w hw).mul_right (factor w)⁻¹)
  have hsel (i : Option I) : (a i • (M i).coefficients) (selected s) * (count s : ℂ)⁻¹ =
      if spherical i ∧ label i = s then a i else 0 := by
    rw [Finsupp.smul_apply, JacquetWeightMultiplicities.coefficients, Finsupp.mapRange_apply,
      smul_eq_mul, hd i s]
    split
    · rw [mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hc), mul_one]
    · simp
  simpa only [hsel] using hsum.mul_right (count s : ℂ)⁻¹

open Unramified

/-- The pullback degree can differ between the source and the spectral side.
Only the powered inducing tuples of terms with nonzero weight need be finite. -/
theorem hasKPRegularExponentSupport_of_weyl
    (l : I → ℕ) (b : I → Fin (r + 1) → ℂˣ) (m : I → Multiset (Fin (r + 1) → ℂˣ))
    (a : I → ℂ) (hm : ∀ i, m i ≤ weylTupleMultiset (b i))
    (hfin : ((fun i => b i ^ l i) '' Function.support a).Finite)
    (z : ℂˣ) (hz : ∀ i, a i ≠ 0 → ∏ j, (b i ^ l i) j = z) :
    HasKPRegularExponentSupport (fun i => a i • (jacquetWeightMultiplicities (l i) (m i)).coefficients) := by
  let E := (fun i => b i ^ l i) '' Function.support a
  let U := (Set.univ : Set (Equiv.Perm (Fin (r + 1))))
  let ev := fun p : (Fin (r + 1) → ℂˣ) × Equiv.Perm (Fin (r + 1)) => tupleWeightCharacter (p.1 ∘ p.2)
  have he : (ev '' (E ×ˢ U)).Finite := (hfin.prod (Set.finite_univ)).image ev
  refine ⟨he.toFinset, fun t => ((z ^ t : ℂˣ) : ℂ), ?_, ?_⟩
  · intro i χ hχ
    rw [Set.Finite.mem_toFinset]
    have hn := Finsupp.mem_support_iff.mp hχ
    simp only [Finsupp.smul_apply, smul_eq_mul, JacquetWeightMultiplicities.coefficients,
      Finsupp.mapRange_apply, jacquetWeightMultiplicities, Multiset.toFinsupp_apply] at hn
    obtain ⟨ha, hc⟩ := mul_ne_zero_iff.mp hn
    have hc' := Multiset.count_ne_zero.mp (Nat.cast_ne_zero.mp hc)
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hc'
    obtain ⟨w, _, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_of_le (hm i) hx)
    exact ⟨(b i ^ l i, w), ⟨⟨i, ha, rfl⟩, Set.mem_univ _⟩, rfl⟩
  · intro χ hχ t
    rw [Set.Finite.mem_toFinset] at hχ
    obtain ⟨⟨x, w⟩, ⟨⟨i, hi, rfl⟩, _⟩, rfl⟩ := hχ
    change ((∏ j, (b i ^ l i) (w j) ^ t : ℂˣ) : ℂ) = _
    rw [Finset.prod_zpow, Equiv.prod_comp w (b i ^ l i), hz i hi]

/-- The contribution at the spherical parameter of the source is recovered
from normalized regular tests when the Jacquet expansions have Weyl support.
The comparison and finiteness hypotheses concern the fixed remaining tests. -/
theorem hasSum_kpRegular_sourceSpectrum
    (l : Option I → ℕ) (hl : ∀ i, l i ≠ 0)
    (b : Option I → Fin (r + 1) → ℂˣ) (m : Option I → Multiset (Fin (r + 1) → ℂˣ))
    (spherical : Option I → Prop) (hsp : spherical none)
    (hs : HasWeylJacquetSupport b spherical m) (a : Option I → ℂ)
    (hfin : ((fun i => b i ^ l i) '' Function.support a).Finite)
    (z : ℂˣ) (hz : ∀ i, a i ≠ 0 → ∏ j, (b i ^ l i) j = z)
    (factor : StrictWeight (r + 1) → ℂ) (hf : ∀ w, factor w ≠ 0)
    (h : ∀ w : StrictWeight (r + 1), w.val (Fin.last r) = 0 →
      let tr := fun i => factor w * ((m i).map (fun x =>
        tupleWeightCharacter x (ofAdd (l i • w.val)))).sum
      HasSum (fun i => a (some i) * tr (some i)) (a none * tr none)) :
    let label := fun i => Eigenvalues.power (Eigenvalues.ofTuple (b i)) (l i)
    HasSum (fun i => if spherical (some i) ∧ label (some i) = label none then a (some i) else 0)
      (a none) := by
  intro label
  let M := fun i => jacquetWeightMultiplicities (l i) (m i)
  let tr := fun i (w : StrictWeight (r + 1)) => factor w * ((m i).map (fun x =>
    tupleWeightCharacter x (ofAdd (l i • w.val)))).sum
  have hd : DetectsSphericalContributors M label spherical oppositeWeightCharacter
      oppositeWeightMultiplicity := by
    intro i s
    exact detectsSphericalContributors_of_weylJacquetSupport (l i) (hl i) b spherical m hs
      (fun j => Eigenvalues.power (Eigenvalues.ofTuple (b j)) (l i)) id
      Function.injective_id (fun _ => rfl) i s
  have he : HasElementaryTraceExpansion M factor tr := by
    intro i w
    rw [show M i = jacquetWeightMultiplicities (l i) (m i) from rfl,
      strictWeightCharacterEvaluation_jacquetWeightMultiplicities]
  have he' := hasKPRegularExponentSupport_of_weyl l b m a (fun i => (hs i).1) hfin z hz
  have hsum :=
    hasSum_kpRegular_spherical M a label spherical _ _ hd he' factor tr hf he h
      (label none) (oppositeWeightMultiplicity_ne_zero _)
  rw [ite_eq_left ⟨hsp, rfl⟩] at hsum
  exact hsum.congr_fun fun i => by split <;> simp_all only

end Langlands.KazhdanPatterson

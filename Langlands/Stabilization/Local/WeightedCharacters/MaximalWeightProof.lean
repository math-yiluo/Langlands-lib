import Langlands.Stabilization.Local.WeightedCharacters.MaximalWeight
import Langlands.Stabilization.Local.WeightedCharacters.SpectralShiftProof
import Langlands.Stabilization.Local.WeightedCharacters.LeviCoefficientProof

/-! # Reindexing the logarithmic derivatives for a maximal Levi -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Local.WeightedCharacters

open Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter Langlands.Stabilization.Coefficient
open Langlands.Global.FunctionalEquationComparison Filter
open scoped _root_.Topology

universe u v

/-- The inverse image of a finite support in the weight quotient is finite. Its sum
with reciprocal multiplicities recovers the original sum. -/
lemma weightClass_fibres {T Q : Type} [Group T] [Group Q] (p : T →* Q)
    (hp : Function.Surjective p) {A : Subgroup T} (hA : A ≤ p.ker)
    (hfin : A.relIndex p.ker ≠ 0) (S : Finset Q) :
    ∃ U : Finset (T ⧸ A), (∀ t, t ∈ U ↔ weightClass p hA t ∈ S) ∧
      U.card = S.card * A.relIndex p.ker ∧
      ∀ f : Q → ℂ, ∑ q ∈ S, f q =
        ∑ t : ↥U, (A.relIndex p.ker : ℂ)⁻¹ * f (weightClass p hA t.val) := by
  classical
  let J := p.ker ⧸ A.subgroupOf p.ker
  have hj : Nat.card J = A.relIndex p.ker := rfl
  let : Finite J := Nat.finite_of_card_ne_zero (by rw [hj]; exact hfin)
  let := Fintype.ofFinite J
  let e : T ⧸ A ≃ Q × J := (Subgroup.quotientEquivProdOfLE hA).trans
    (Equiv.prodCongr (QuotientGroup.quotientKerEquivOfSurjective p hp).toEquiv (Equiv.refl J))
  have he (t : T ⧸ A) : weightClass p hA t = (e t).1 := rfl
  let U := (S ×ˢ (Finset.univ : Finset J)).map e.symm.toEmbedding
  have hc : Fintype.card J = A.relIndex p.ker := (Nat.card_eq_fintype_card.symm.trans hj)
  refine ⟨U, ?_, ?_, ?_⟩
  · intro t
    unfold U
    rw [he, Finset.mem_map]
    simp only [Equiv.coe_toEmbedding, e.symm_apply_eq, exists_eq_right, Finset.mem_product,
      Finset.mem_univ, and_true]
  · simp only [U, Finset.card_map, Finset.card_product, Finset.card_univ, hc]
  · intro f
    rw [Finset.univ_eq_attach, Finset.sum_attach U
      (fun t => (A.relIndex p.ker : ℂ)⁻¹ * f (weightClass p hA t)), Finset.sum_map,
      Finset.sum_product]
    apply Finset.sum_congr rfl
    intro q _
    simp only [Equiv.coe_toEmbedding, he, e.apply_symm_apply, Finset.sum_const,
      Finset.card_univ, hc, nsmul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hfin), one_mul]

private lemma weight_sum {Q : Type} {S : Finset Q} {M : Q → ℂ → ℂ} {F : ℂ → ℂ}
    (h : MeromorphicEq (weightRatio F) (∏ q ∈ S, weightRatio (M q)))
    (hm : ∀ q ∈ S, NonzeroMeromorphic (weightRatio (M q))) (vol : ℝ) :
    MeromorphicEq (maximalWeight vol F) (fun z => ∑ q ∈ S, maximalWeight vol (M q) z) := by
  intro z
  have hr : ∀ᶠ w in 𝓝[≠] z, ∀ q ∈ S, weightRatio (M q) w ≠ 0 ∧
      DifferentiableAt ℂ (weightRatio (M q)) w := by
    apply (eventually_all_finset S).mpr
    intro q hq
    filter_upwards [(hm q hq).eventually_ne_zero z, ((hm q hq).1 z).eventually_analyticAt]
      with w hn ha using ⟨hn, ha.differentiableAt⟩
  filter_upwards [logDeriv_congr_nhdsNE (h z), hr] with w hd hw
  simp only [maximalWeight, hd]
  rw [logDeriv_prod (f := fun q => weightRatio (M q)) (s := S)
    (fun q hq => (hw q hq).1) (fun q hq => (hw q hq).2), Finset.mul_sum]

private lemma index_identity {T : Type} [Group T] {A B K : Subgroup T}
    (hAB : A ≤ B) (hBK : B ≤ K) (h : A.relIndex K ≠ 0) :
    B.relIndex K ≠ 0 ∧ (A.relIndex B : ℚ)⁻¹ * (B.relIndex K : ℚ)⁻¹ = (A.relIndex K : ℚ)⁻¹ := by
  rw [← Subgroup.relIndex_mul_relIndex A B K hAB hBK] at h ⊢
  exact ⟨right_ne_zero_of_mul h, by rw [Nat.cast_mul, mul_inv]⟩

/-- The maximal Levi stabilization identity for one weight. -/
theorem maximalWeightStabilization : MaximalWeightStatement.{u,v} := by
  intro W _ _ L R a b E ι hi hc hE hG G hR hn α ha T A p hp hπ hA hfin I N hN x hx g hnorm hco V P h F hF
  obtain ⟨_, hratio, _, hs⟩ := spectralShift R G α N hN x (fun i => E.le (hx i)) h F hF
  obtain ⟨k, S, hS, hprod⟩ := hs E hR hn ha hx hnorm hco
  obtain ⟨U, hU, hcard, hsum⟩ := weightClass_fibres p hp hA hfin S
  refine ⟨k, S, U, ?_, ?_, hS, hU, hcard, ?_⟩
  · intro vol
    exact (Meromorphic.const ((vol : ℂ) / 2)).mul (hratio.1.deriv.div hratio.1)
  · intro t z hz
    obtain ⟨w, hw, he⟩ := hπ t
    have : w = z := Subtype.ext (hi (hw.trans hz.symm))
    subst w
    exact he
  intro M hM D B hD
  have coeff (t : ↥U) : A ≤ B t ∧ (B t).relIndex p.ker ≠ 0 ∧
      iLevi (D t) E * ((B t).relIndex p.ker : ℚ)⁻¹ = (A.relIndex p.ker : ℚ)⁻¹ := by
    obtain ⟨he, _, hxE, hH, hBK⟩ := hD t
    obtain ⟨hle, _, _, hcoeff⟩ := leviCoefficient (D t) E ι hi hc he hE hxE hG hH
    have hAB : A ≤ B t := fun _ hz => ⟨hle hz, hz.2⟩
    have hidx : iLevi (D t) E = (A.relIndex (B t) : ℚ)⁻¹ := by
      unfold A B
      rw [Subgroup.relIndex_subgroupOf inf_le_right]
      exact hcoeff
    rw [hidx]
    exact ⟨hAB, index_identity hAB hBK hfin⟩
  refine ⟨coeff, ?_⟩
  intro vol z
  have hv := weight_sum (hprod M hM) (fun q hq => weightRatio_nonzero
    (hM q hq).nonzeroMeromorphic) vol z
  filter_upwards [hv] with w hw
  rw [hw, hsum (fun q => maximalWeight vol (M q) w)]
  apply Finset.sum_congr rfl
  intro t _
  have e := congrArg (fun r : ℚ => (r : ℂ)) (coeff t).2.2
  push_cast at e
  unfold stableMaximalWeight
  rw [← mul_assoc, e]

end Langlands.Stabilization.Local.WeightedCharacters

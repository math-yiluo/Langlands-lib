import Langlands.Stabilization.Local.WeightedReal.OrbitalSpan
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Algebra.Module.BigOperators

/-! # Proof of descent to the span of orbital integrals -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u v w

/-- Every finite relation among the values of `O` is satisfied by the values
of `J`. The indices of a relation are grouped by class of `r`, each class is
rewritten through one representative, and independence on the representatives
kills each grouped term. -/
theorem linearCombination_eq_zero_of_spanDescent {T : Type u} {P : Type v} {Q : Type w}
    [AddCommGroup P] [Module ℂ P] [AddCommGroup Q] [Module ℂ Q]
    (r : T → T → Prop) (O : T → P) (J : T → Q) (hr : Equivalence r)
    (hc : ∀ t s : T, r t s → ∃ c : ℂ, O s = c • O t ∧ J s = c • J t)
    (hind : ∀ (s : Finset T) (a : T → ℂ), (s : Set T).Pairwise (fun t u => ¬ r t u) →
        ∑ t ∈ s, a t • O t = 0 → ∀ t ∈ s, a t • O t = 0)
    (hz : ∀ t : T, O t = 0 → J t = 0) (l : T →₀ ℂ)
    (hl : Finsupp.linearCombination ℂ O l = 0) :
    Finsupp.linearCombination ℂ J l = 0 := by
  classical
  let S : Setoid T := ⟨r, hr⟩
  let rep : T → T := fun t => (Quotient.mk S t).out
  have hrep : ∀ t, r (rep t) t := fun t => Quotient.mk_out (s := S) t
  have key : ∀ t, ∃ c : ℂ, O t = c • O (rep t) ∧ J t = c • J (rep t) :=
    fun t => hc _ _ (hrep t)
  choose κ hκO hκJ using key
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at hl ⊢
  let R : Finset T := l.support.image rep
  let b : T → ℂ := fun u => ∑ t ∈ l.support with rep t = u, l t * κ t
  have hmaps : ∀ t ∈ l.support, rep t ∈ R := fun t ht => Finset.mem_image_of_mem rep ht
  have hsumO : ∑ u ∈ R, b u • O u = ∑ t ∈ l.support, l t • O t := by
    simp only [b, Finset.sum_smul]
    rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun t => l t • O t)]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun t ht => ?_
    obtain ⟨-, rfl⟩ := Finset.mem_filter.1 ht
    rw [hκO t, mul_smul]
  have hsumJ : ∑ u ∈ R, b u • J u = ∑ t ∈ l.support, l t • J t := by
    simp only [b, Finset.sum_smul]
    rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun t => l t • J t)]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun t ht => ?_
    obtain ⟨-, rfl⟩ := Finset.mem_filter.1 ht
    rw [hκJ t, mul_smul]
  have hpair : (R : Set T).Pairwise (fun t u => ¬ r t u) := by
    intro u hu v hv huv hruv
    apply huv
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hu)
    obtain ⟨t', -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hv)
    have hq : Quotient.mk S t = Quotient.mk S t' :=
      Quotient.sound (hr.trans (hr.symm (hrep t)) (hr.trans hruv (hrep t')))
    simp only [rep, hq]
  have hzero := hind R b hpair (hsumO.trans hl)
  rw [← hsumJ]
  refine Finset.sum_eq_zero fun u hu => ?_
  rcases smul_eq_zero.1 (hzero u hu) with h | h
  · rw [h, zero_smul]
  · rw [hz u h, smul_zero]

/-- Descent to the span of `O`, proved by factoring the linear combination
map of `J` through the quotient by the kernel of the linear combination map
of `O`, whose range is the span. -/
theorem spanDescent {T : Type u} {P : Type v} {Q : Type w}
    [AddCommGroup P] [Module ℂ P] [AddCommGroup Q] [Module ℂ Q]
    (r : T → T → Prop) (O : T → P) (J : T → Q) : SpanDescentStatement r O J := by
  intro hr hc hind hz
  classical
  let lcO := Finsupp.linearCombination ℂ O
  let lcJ := Finsupp.linearCombination ℂ J
  have hker : LinearMap.ker lcO ≤ LinearMap.ker lcJ := fun l hl =>
    linearCombination_eq_zero_of_spanDescent r O J hr hc hind hz l hl
  have hrange : orbitalSpan O = LinearMap.range lcO :=
    (Finsupp.range_linearCombination (R := ℂ) (v := O)).symm
  let L : orbitalSpan O →ₗ[ℂ] Q :=
    ((LinearMap.ker lcO).liftQ lcJ hker).comp
      (lcO.quotKerEquivRange.symm.toLinearMap.comp
        (LinearEquiv.ofEq _ _ hrange).toLinearMap)
  have hLt : ∀ t : T, L ⟨O t, mem_orbitalSpan O t⟩ = J t := by
    intro t
    have h1 : LinearEquiv.ofEq _ _ hrange ⟨O t, mem_orbitalSpan O t⟩ =
        lcO.quotKerEquivRange (Submodule.Quotient.mk (Finsupp.single t 1)) := by
      apply Subtype.ext
      simp [lcO]
    simp only [L, LinearMap.comp_apply, LinearEquiv.coe_coe, h1,
      LinearEquiv.symm_apply_apply, Submodule.liftQ_apply]
    simp [lcJ]
  refine ⟨L, hLt, fun L' hL' => ?_⟩
  refine LinearMap.ext_on (Submodule.span_span_coe_preimage (R := ℂ) (s := Set.range O)) ?_
  rintro ⟨x, hx⟩ ⟨t, rfl⟩
  exact (hL' t).trans (hLt t).symm

end Langlands.Stabilization.Local.WeightedReal

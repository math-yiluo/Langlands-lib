import Langlands.Stabilization.Ordinary.FormalReduction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! # Isolating coefficients on a discrete infinitesimal-character slice -/

noncomputable section

open scoped Classical

namespace Langlands.Stabilization.Ordinary.Spectral

/-- At a fixed parameter, each test sees only finitely many characters.
Independence concerns arbitrary coefficients on the entire index set. -/
structure CharacterCoordinates (X α : Type*) [AddCommGroup X] [Module ℂ X] where
  eval : X →ₗ[ℂ] (α →₀ ℂ)
  independent : IndependentOn (fun a x => eval x a) Set.univ

namespace CharacterCoordinates

variable {X α : Type*} [AddCommGroup X] [Module ℂ X]

/-- A finite criterion for independence on the given tests. Each index
must occur in some finite independent family visible on a subspace. -/
theorem independent_of_finite (χ : α → X →ₗ[ℂ] ℂ) (U : Set X)
    (h : ∀ a, ∃ (V : Submodule ℂ X) (s : Set α), (V : Set X) ⊆ U ∧ s.Finite ∧ a ∈ s ∧
      (∀ b ∉ s, ∀ x ∈ V, χ b x = 0) ∧
      LinearIndependent ℂ (fun b : s => (χ b.val).comp V.subtype)) :
    IndependentOn (fun a x => χ a x) U := by
  intro c _ hc
  funext a
  obtain ⟨V, s, hv, hf, ha, hz, hi⟩ := h a
  let _ := hf.fintype
  refine Fintype.linearIndependent_iff.mp hi (fun b => c b.val) ?_ ⟨a, ha⟩
  apply LinearMap.ext
  intro x
  have hs : Function.support (fun b => c b * χ b x.val) ⊆ s := by
    intro b hb
    by_contra hn
    exact hb (by simp [hz b hn x.val x.property])
  have hx := hc x.val (hv x.property)
  rw [← tsum_subtype_eq_of_support_subset hs, tsum_fintype] at hx
  simpa only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    Submodule.subtype_apply, smul_eq_mul, LinearMap.zero_apply] using hx

private theorem dual_sum (d : (α →₀ ℂ) →ₗ[ℂ] ℂ) (v : α →₀ ℂ) :
    HasSum (fun a => d (Finsupp.single a 1) * v a) (d v) := by
  have he : ∑ a ∈ v.support, d (Finsupp.single a 1) * v a = d v := by
    calc
      _ = ∑ a ∈ v.support, d (Finsupp.single a (v a)) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [mul_comm, ← smul_eq_mul, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
      _ = _ := by rw [← map_sum]; exact congrArg d (Finsupp.sum_single v)
  rw [← he]
  exact hasSum_sum_of_ne_finset_zero fun a ha => by
    rw [Finsupp.notMem_support_iff.mp ha, mul_zero]

/-- Relative isolation. Independence on a subspace isolates every coordinate
in `C` there, provided all the other characters kill the subspace. -/
theorem exists_test (e : X →ₗ[ℂ] (α →₀ ℂ)) (U : Submodule ℂ X) (C : Set α)
    (hi : IndependentOn (fun a : C => fun x => e x a.val) U)
    (hz : ∀ a ∉ C, ∀ x ∈ U, e x a = 0) {a : α} (ha : a ∈ C) :
    ∃ x ∈ U, e x = Finsupp.single a 1 := by
  change Finsupp.single a 1 ∈ U.map e
  by_contra hn
  obtain ⟨d, hd, h⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  apply hd
  refine coeff_eq_zero_of_independentOn (χ := fun b x => e x b) hi hz
    (b := fun b => d (Finsupp.single b 1)) (fun x _ => (dual_sum d (e x)).summable)
    (fun x hx => ?_) a ha
  rw [(dual_sum d (e x)).tsum_eq]
  have hm : d (e x) ∈ (U.map e).map d := ⟨e x, ⟨x, hx, rfl⟩, rfl⟩
  rwa [h, Submodule.mem_bot] at hm

variable (E : CharacterCoordinates X α)

theorem exists_single (a : α) : ∃ x, E.eval x = Finsupp.single a 1 := by
  change Finsupp.single a 1 ∈ LinearMap.range E.eval
  by_contra hn
  obtain ⟨d, hd, h⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  apply hd
  refine congrFun (E.independent (fun b => d (Finsupp.single b 1))
    (fun x _ => (dual_sum d (E.eval x)).summable) (fun x _ => ?_)) a
  rw [(dual_sum d (E.eval x)).tsum_eq]
  have hm : d (E.eval x) ∈ (LinearMap.range E.eval).map d :=
    ⟨E.eval x, ⟨x, rfl⟩, rfl⟩
  rwa [h, Submodule.mem_bot] at hm

/-- A test isolating the indicated character within the slice. -/
def test (a : α) : X := (E.exists_single a).choose

@[simp] theorem eval_test (a : α) : E.eval (E.test a) = Finsupp.single a 1 :=
  (E.exists_single a).choose_spec

theorem test_eq (s : X →ₗ[ℂ] ℂ) (h : E.eval.ker ≤ s.ker)
    (a : α) {x : X} (hx : E.eval x = Finsupp.single a 1) : s (E.test a) = s x := by
  rw [← sub_eq_zero, ← map_sub]
  exact h (by rw [LinearMap.mem_ker, map_sub, E.eval_test, hx, sub_self])

/-- Every form factoring through the character values has a pointwise
finite expansion with coefficients computed by single tests. -/
theorem expansion (s : X →ₗ[ℂ] ℂ) (h : E.eval.ker ≤ s.ker) (x : X) :
    HasSum (fun a => s (E.test a) * E.eval x a) (s x) := by
  let r := Finsupp.linearCombination ℂ E.test
  have hr : E.eval.comp r = LinearMap.id := by
    apply Finsupp.lhom_ext
    intro a z
    simp [r, Finsupp.linearCombination_single, Finsupp.smul_single]
  have he : s (r (E.eval x)) = s x := by
    rw [← sub_eq_zero, ← map_sub]
    apply h
    rw [LinearMap.mem_ker, map_sub, ← LinearMap.comp_apply, hr, LinearMap.id_apply, sub_self]
  have hsum := dual_sum (s.comp r) (E.eval x)
  rw [LinearMap.comp_apply, he] at hsum
  simpa [r, Finsupp.linearCombination_single] using hsum

theorem ext_iff (s r : X →ₗ[ℂ] ℂ) (hs : E.eval.ker ≤ s.ker) (hr : E.eval.ker ≤ r.ker) :
    s = r ↔ ∀ a, s (E.test a) = r (E.test a) := by
  refine ⟨fun h _ => by rw [h], fun h => LinearMap.ext fun x => ?_⟩
  exact (E.expansion s hs x).unique ((E.expansion r hr x).congr_fun fun a => by rw [h a])

theorem coeff_zero (s : X →ₗ[ℂ] ℂ) (h : E.eval.ker ≤ s.ker) (U : Submodule ℂ X)
    (C : Set α) (hi : IndependentOn (fun a : C => fun x => E.eval x a.val) U)
    (hz : ∀ a ∉ C, ∀ x ∈ U, E.eval x a = 0) (hs : U ≤ s.ker)
    {a : α} (ha : a ∈ C) : s (E.test a) = 0 := by
  obtain ⟨x, hx, he⟩ := exists_test E.eval U C hi hz ha
  rw [E.test_eq s h a he]
  exact hs hx

end CharacterCoordinates

end Langlands.Stabilization.Ordinary.Spectral

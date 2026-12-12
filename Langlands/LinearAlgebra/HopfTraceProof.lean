import Langlands.LinearAlgebra.HopfTraceStatement
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.LinearCombination

/-! # Proof of the Hopf trace formula -/

noncomputable section

open scoped BigOperators

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Langlands.LinearAlgebra

universe u v

private theorem trace_submodule_add_quotient {𝕜 E : Type*} [Field 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [FiniteDimensional 𝕜 E] (A : Module.End 𝕜 E) (p : Submodule 𝕜 E)
    (hA : Set.MapsTo A p p) :
    LinearMap.trace 𝕜 E A = LinearMap.trace 𝕜 p (A.restrict hA) +
      LinearMap.trace 𝕜 (E ⧸ p) (p.mapQ p A (fun _ hx => hA hx)) := by
  obtain ⟨s, hs⟩ := Submodule.exists_isCompl p
  let P := p.projectionOnto s hs
  let Q := s.projectionOnto p hs.symm
  let e := p.quotientEquivOfIsCompl s hs
  have hP : P.comp (A.comp p.subtype) = A.restrict hA := by
    apply LinearMap.ext
    intro x
    change P (A x) = A.restrict hA x
    exact p.projectionOnto_apply_left hs (A.restrict hA x)
  have hQ : Q.comp (A.comp s.subtype) = e.conj (p.mapQ p A (fun _ hx => hA hx)) := by
    apply LinearMap.ext
    intro x
    rw [LinearEquiv.conj_apply_apply]
    rfl
  calc
    _ = LinearMap.trace 𝕜 E (A.comp (p.subtype.comp P + s.subtype.comp Q)) := by
      rw [Submodule.subtype_comp_projectionOnto_add_eq_id, LinearMap.comp_id]
    _ = LinearMap.trace 𝕜 p (P.comp (A.comp p.subtype)) +
          LinearMap.trace 𝕜 s (Q.comp (A.comp s.subtype)) := by
      rw [LinearMap.comp_add, map_add, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc,
        LinearMap.trace_comp_comm' P, LinearMap.trace_comp_comm' Q]
    _ = _ := by rw [hP, hQ, LinearMap.trace_conj']

/-- Sum trace additivity over the cocycle and coboundary exact sequences. -/
theorem hopfTrace : HopfTraceStatement.{u, v} := by
  intro 𝕜 _ C _ _ _ Z B A hZ hB d hsurj hker hcomm N hzero htop
  let AZ (q : ℕ) := (A q).restrict (hZ q)
  let AB (q : ℕ) := (AZ q).restrict (hB q)
  let AH (q : ℕ) := (B q).mapQ (B q) (AZ q) (fun _ hx => hB q hx)
  let a (q : ℕ) := LinearMap.trace 𝕜 (C q) (A q)
  let b (q : ℕ) := LinearMap.trace 𝕜 (B q) (AB q)
  let c (q : ℕ) := LinearMap.trace 𝕜 (Z q ⧸ B q) (AH q)
  have hquot (q : ℕ) :
      LinearMap.trace 𝕜 (C q ⧸ Z q) ((Z q).mapQ (Z q) (A q) (fun _ hx => hZ q hx)) =
        b (q + 1) := by
    let e := ((Z q).quotEquivOfEq (LinearMap.ker (d q)) (hker q).symm).trans
      ((d q).quotKerEquivOfSurjective (hsurj q))
    have he (x : C q) : e ((Z q).mkQ x) = d q x := rfl
    have hconj : e.conj ((Z q).mapQ (Z q) (A q) (fun _ hx => hZ q hx)) = AB (q + 1) := by
      apply LinearMap.ext
      intro z
      obtain ⟨x, rfl⟩ := hsurj q z
      rw [← he x, LinearEquiv.conj_apply_apply, e.symm_apply_apply]
      change e ((Z q).mkQ (A q x)) = AB (q + 1) (e ((Z q).mkQ x))
      rw [he, he]
      exact LinearMap.congr_fun (hcomm q) x
    rw [← LinearMap.trace_conj' _ e, hconj]
  have hdegree (q : ℕ) : a q = b q + c q + b (q + 1) := by
    have h₁ := trace_submodule_add_quotient (A q) (Z q) (hZ q)
    have h₂ := trace_submodule_add_quotient (AZ q) (B q) (hB q)
    rw [hquot q, h₂] at h₁
    exact h₁
  have hb₀ : b 0 = 0 := by
    let := hzero
    have hz : AB 0 = 0 := Subsingleton.elim _ _
    simp [b, hz]
  have hbtop : b (N + 1) = 0 := by
    let := htop
    have hz : AB (N + 1) = 0 := Subsingleton.elim _ _
    simp [b, hz]
  have hsum (m : ℕ) :
      (∑ q ∈ Finset.range m, (-1 : 𝕜) ^ q * a q) + (-1 : 𝕜) ^ m * b m =
        ∑ q ∈ Finset.range m, (-1 : 𝕜) ^ q * c q := by
    induction m with
    | zero => simp [hb₀]
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ (f := fun q => (-1 : 𝕜) ^ q * c q),
        hdegree m, pow_succ]
      linear_combination ih
  simpa only [hbtop, mul_zero, add_zero, a, c, AH, AZ] using hsum (N + 1)

end Langlands.LinearAlgebra

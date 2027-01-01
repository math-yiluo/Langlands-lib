import Langlands.Endoscopy.Classification.LocalPrincipalRootRegular

/-! # Finite exceptions for powers and restricted root arguments -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PrincipalCuts
open SimultaneousTransfer _root_.Polynomial
universe u v w

namespace RootLine

variable {F : Type u} [Field F] {K : Type v} [Field K] [Algebra F K]

private theorem finite_pow_fiber {A : Type*} (f : A → K) (hf : Function.Injective f)
    (n : ℕ) (hn : 0 < n) (c : K) : Set.Finite {a | f a ^ n = c} := by
  have h := (Polynomial.finite_setOfPred_isRoot (Polynomial.X_pow_sub_C_ne_zero hn c)).preimage
    hf.injOn
  simpa only [Set.preimage_ofPred_eq, Polynomial.IsRoot.def, eval_sub, eval_pow,
    eval_X, eval_C, sub_eq_zero] using h

private theorem finite_fiber (t : Fˣ) (m : ℤ) (c : K) (hm : m ≠ 0) :
    Set.Finite {a : Fˣ | (algebraMap F K ((a / t : Fˣ) : F)) ^ m = c} := by
  let f := fun a : Fˣ => algebraMap F K ((a / t : Fˣ) : F)
  have hf : Function.Injective f := by
    intro a b h
    exact div_left_injective (Units.ext ((algebraMap F K).injective h))
  cases m with
  | ofNat n =>
    simpa only [Int.ofNat_eq_natCast, zpow_natCast] using
      finite_pow_fiber f hf n (Nat.pos_of_ne_zero (fun he => hm (by rw [he]; rfl))) c
  | negSucc n =>
    simpa only [zpow_negSucc, inv_pow] using
      finite_pow_fiber (fun a => (f a)⁻¹) (inv_injective.comp hf) (n+1) (by omega) c

/-- Test any polynomial in one moving norm. -/
theorem finite_bad (t : Fˣ) (P : Polynomial K) (z : Kˣ) (m : ℤ) (hz : P.eval (z : K) ≠ 0) :
    Set.Finite {a : Fˣ | P.eval ((z : K) * (algebraMap F K ((a / t : Fˣ) : F)) ^ m) = 0} := by
  by_cases hm : m = 0
  · simp [hm, hz]
  have hP : P ≠ 0 := by intro he; exact hz (by rw [he, eval_zero])
  let f := fun a : Fˣ => (z : K) * (algebraMap F K ((a / t : Fˣ) : F)) ^ m
  change (f ⁻¹' {x | IsRoot P x}).Finite
  refine (Polynomial.finite_setOfPred_isRoot hP).preimage' (fun c _ => ?_)
  refine (finite_fiber t m ((z : K)⁻¹ * c) hm).subset ?_
  intro a ha
  change f a = c at ha
  change _ = (z : K)⁻¹ * c
  rw [← ha]
  exact (inv_mul_cancel_left₀ z.ne_zero _).symm

private theorem polynomial_of_finite {s : Set Fˣ} (hs : s.Finite) :
    ∃ p : Polynomial F, p ≠ 0 ∧ ∀ a : Fˣ, p.eval (a : F) ≠ 0 ↔ a ∉ s := by
  classical
  refine ⟨∏ b ∈ hs.toFinset, (X - C (b : F)), Finset.prod_ne_zero_iff.mpr
    (fun b _ => X_sub_C_ne_zero _), fun a => ?_⟩
  rw [eval_prod, Finset.prod_ne_zero_iff]
  simp only [Set.Finite.mem_toFinset, eval_sub, eval_X, eval_C, sub_ne_zero, Ne,
    Units.val_inj]
  exact ⟨fun h he => h a he rfl, fun h _ hb he => h (he.symm ▸ hb)⟩

/-- Exclude a separate prescribed value for each power, allowing zero weights. -/
theorem avoid (t : Fˣ) {I : Type w} [Finite I] (m : I → ℤ) (c : I → K)
    (h : ∀ i, ∃ a : Fˣ, (algebraMap F K ((a / t : Fˣ) : F)) ^ m i ≠ c i) :
    ∃ p : Polynomial F, p ≠ 0 ∧ ∀ a : Fˣ, p.eval (a : F) ≠ 0 ↔
      ∀ i, (algebraMap F K ((a / t : Fˣ) : F)) ^ m i ≠ c i := by
  let bad := fun i => {a : Fˣ | (algebraMap F K ((a / t : Fˣ) : F)) ^ m i = c i}
  have hf (i) : (bad i).Finite := by
    by_cases hm : m i = 0
    · obtain ⟨a, ha⟩ := h i
      rw [hm, zpow_zero] at ha
      simp [bad, hm, ha]
    exact finite_fiber t _ _ hm
  obtain ⟨p, hp, he⟩ := polynomial_of_finite (Set.finite_iUnion hf)
  refine ⟨p, hp, fun a => (he a).trans ?_⟩
  simp [bad]

private def argumentPoly (b : Bool) (s : ℂˣ) (d : Kˣ) : Polynomial K :=
  if s = 1 then 1
  else if b then
    if s = -1 then X + 1 else (X ^ 2 - 1) * C (d : K)⁻¹
  else (X - 1) * C (d : K)⁻¹

private theorem argumentPoly_eval (b : Bool) (s : ℂˣ) (d z : Kˣ) :
    (argumentPoly b s d).eval (z : K) = rootArgument b s z d := by
  unfold argumentPoly rootArgument
  split_ifs <;> simp [div_eq_mul_inv]

theorem finite_irregular (t : Fˣ) (L : RootLine F) :
    Set.Finite {a : Fˣ | ¬L.RegularScalar (a / t)} := by
  let bad (α : ↥L.D.R) := {a : Fˣ | rootArgument (L.D.b α) (L.D.s α)
    (L.D.z α * Units.map (algebraMap F L.D.K).toMonoidHom (a / t) ^ L.weight α) (L.D.a α) = 0}
  have hf (α : ↥L.D.R) : (bad α).Finite := by
    let P := argumentPoly (L.D.b α) (L.D.s α) (L.D.a α)
    have hp : P.eval (L.D.z α : L.D.K) ≠ 0 := by
      unfold P
      rw [argumentPoly_eval]
      exact L.D.regular _ α.property
    refine (finite_bad t P (L.D.z α) (L.weight α) hp).subset ?_
    intro a ha
    simp only [bad, Set.mem_ofPred_eq, ← argumentPoly_eval, Units.val_mul, Units.val_zpow_eq_zpow_val,
      Units.coe_map] at ha
    exact ha
  refine (Set.finite_iUnion hf).subset ?_
  intro a ha
  by_contra h
  apply ha
  intro α hα hz
  exact h (Set.mem_iUnion.mpr ⟨⟨α, hα⟩, hz⟩)

theorem regular_family (t : Fˣ) {I : Type w} [Finite I] (L : I → RootLine F) :
    ∃ p : Polynomial F, p.eval (t : F) ≠ 0 ∧
      ∀ a : Fˣ, p.eval (a : F) ≠ 0 → ∀ i, (L i).RegularScalar (a / t) := by
  obtain ⟨p, _, he⟩ := polynomial_of_finite (Set.finite_iUnion (fun i => (L i).finite_irregular t))
  refine ⟨p, (he t).mpr ?_, fun a ha i => ?_⟩
  · intro h
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
    apply hi
    intro α hα
    simpa using (L i).D.regular α hα
  · by_contra hn
    exact (he a).mp ha (Set.mem_iUnion.mpr ⟨i, hn⟩)

end RootLine

theorem rootRegular : RootRegularStatement.{u,v,w} := by
  intro F _ t
  refine ⟨?_, ?_, ?_⟩
  · intro K _ _
    exact RootLine.finite_bad t
  · intro K _ _ I _
    exact RootLine.avoid t
  · intro I _
    exact RootLine.regular_family t

end Langlands.Endoscopy.Classification.PrincipalCuts

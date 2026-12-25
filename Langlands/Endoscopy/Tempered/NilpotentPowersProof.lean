import Langlands.Endoscopy.Tempered.NilpotentPowersStatement

/-! # Independence from a nilpotent chain -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Matrix
namespace NilpotentPowers

private theorem chain {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (f : Module.End K V) (n : ℕ) (x : V) (hn : (f ^ n) x ≠ 0) (hz : (f ^ (n+1)) x = 0) :
    LinearIndependent K (fun i : Fin (n+1) => (f ^ i.val) x) := by
  induction n generalizing x with
  | zero =>
    change LinearIndependent K (fun i : Fin 1 => (f ^ i.val) x)
    apply linearIndependent_unique_iff.mpr
    exact hn
  | succ n ih =>
    rw [linearIndependent_finSucc]
    have he : Fin.tail (fun i : Fin (n+1+1) => (f ^ i.val) x) =
        fun i : Fin (n+1) => (f ^ i.val) (f x) := by
      funext i
      change (f ^ (i.val + 1)) x = _
      rw [pow_succ, Module.End.mul_apply]
    rw [he]
    refine ⟨ih (f x) (by rwa [← Module.End.mul_apply, ← pow_succ])
      (by rwa [← Module.End.mul_apply, ← pow_succ]), ?_⟩
    have hs : Submodule.span K (Set.range (fun i : Fin (n+1) => (f ^ i.val) (f x))) ≤
        LinearMap.ker (f ^ (n+1)) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, ← Module.End.mul_apply, ← pow_add,
        add_comm, pow_add, Module.End.mul_apply, ← Module.End.mul_apply (f ^ (n+1)) f,
        ← pow_succ, hz, map_zero]
    intro h
    apply hn
    simpa [LinearMap.mem_ker] using hs h

private theorem bound {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι K) (n : ℕ) (hz : X ^ (n+1) = 0) (hn : X ^ n ≠ 0) : n ≤ X.rank := by
  let f := Matrix.toLin' X
  have hn' : f ^ n ≠ 0 := by
    rw [show f = Matrix.toLin' X from rfl, ← Matrix.toLin'_pow]
    exact (map_ne_zero_iff _ Matrix.toLin'.injective).mpr hn
  obtain ⟨x, hx⟩ : ∃ x, (f ^ n) x ≠ 0 := by
    by_contra! h
    exact hn' (LinearMap.ext h)
  have hf : f ^ (n+1) = 0 := by rw [show f = Matrix.toLin' X from rfl, ← toLin'_pow, hz, map_zero]
  have hi := (chain f n x hx (by rw [hf, LinearMap.zero_apply])).comp Fin.succ (Fin.succ_injective n)
  have hs : Submodule.span K (Set.range ((fun i : Fin (n+1) => (f ^ i.val) x) ∘ Fin.succ)) ≤
      LinearMap.range f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    refine ⟨(f ^ i.val) x, ?_⟩
    change f _ = (f ^ (i.val + 1)) x
    rw [pow_succ', Module.End.mul_apply]
  have h := Submodule.finrank_mono hs
  rw [finrank_span_eq_card hi, Fintype.card_fin] at h
  exact h

end NilpotentPowers

theorem nilpotentPowers : NilpotentPowersStatement := by
  intro K _ ι _ _ X n hz hn
  have hi : LinearIndependent K (fun j : Fin (n+1) => X ^ j.val) := by
    have hh := NilpotentPowers.chain (LinearMap.mulLeft K X) n 1
      (by simpa [LinearMap.pow_mulLeft] using hn) (by simp [LinearMap.pow_mulLeft, hz])
    simpa [LinearMap.pow_mulLeft] using hh
  refine ⟨NilpotentPowers.bound X n hz hn, hi, ?_⟩
  intro m hnm Z c hZ hZX
  subst n
  let k : Option (Fin m) → Fin (2*m+1) := fun j =>
    j.elim 0 (fun i => ⟨2*i.val + 1 + 1, by omega⟩)
  have hk : Function.Injective k := by
    intro i j h
    have he := congrArg Fin.val h
    cases i <;> cases j <;> simp [k] at he ⊢
    omega
  rw [Fintype.linearIndependent_iff]
  intro a ha
  rw [Fintype.sum_option] at ha
  let b : Option (Fin m) → K := fun j => j.elim (a none * c) (fun i => a (some i))
  have hb : ∀ j, b j = 0 := by
    apply Fintype.linearIndependent_iff.mp (hi.comp k hk)
    rw [Fintype.sum_option]
    have h := congrArg (fun M => M * X) ha
    simp only [Option.elim_some, Option.elim_none, Matrix.add_mul, Finset.sum_mul,
      Matrix.smul_mul, hZX, smul_smul, ← pow_succ, zero_mul] at h
    simpa [Function.comp_def, b, k] using h
  have he (i : Fin m) : a (some i) = 0 := hb (some i)
  simp only [he, zero_smul, Finset.sum_const_zero, add_zero, Option.elim_none] at ha
  rintro (_ | i)
  · exact (smul_eq_zero.mp ha).resolve_right hZ
  · exact he i

end Langlands.Endoscopy.Tempered

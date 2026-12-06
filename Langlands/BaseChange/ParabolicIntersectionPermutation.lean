import Langlands.BaseChange.ConjugacyIntersectionCount
import Langlands.BaseChange.InvariantFlagPermutation
import Langlands.BaseChange.ParabolicFlagGeometry
import Mathlib.Data.List.OfFn
import Mathlib.GroupTheory.GroupAction.Quotient

namespace Langlands.BaseChange

universe u v

open GeneralLinear Module ConjugatePairRefinementRankProof
open scoped Matrix

private abbrev FlagFamily {K : Type u} [Field K] {V : Type v}
    [AddCommGroup V] [Module K V] {T : Module.End K V} {m : ℕ}
    (d : Fin m → ℕ) (L U : InvariantSubspace T) :=
  {F : Fin (m + 1) → InvariantSubspace T //
    F 0 = L ∧ F (Fin.last m) = U ∧
      ∀ i : Fin m, IsFlagStep (d i) (F i.castSucc).1 (F i.succ).1}

private def flagFamilyCons {K : Type u} [Field K] {V : Type v}
    [AddCommGroup V] [Module K V] {T : Module.End K V} {m : ℕ}
    (d : Fin (m + 1) → ℕ) (L U : InvariantSubspace T) :
    FlagFamily d L U ≃
      (Σ M : InvariantSubspace T, PLift (IsFlagStep (d 0) L.1 M.1) ×
        FlagFamily (fun i => d i.succ) M U) where
  toFun F := by
    let M := F.1 (Fin.succ (0 : Fin (m + 1)))
    refine ⟨M, ⟨?_⟩, ⟨fun i => F.1 i.succ, rfl, ?_, ?_⟩⟩
    · have h := F.2.2.2 0
      rw [Fin.castSucc_zero, F.2.1] at h
      exact h
    · change F.1 (Fin.last m).succ = U
      rw [Fin.succ_last]
      exact F.2.2.1
    · intro i
      simpa only [Fin.castSucc_succ] using F.2.2.2 i.succ
  invFun := fun ⟨M, hLM, F⟩ => by
    refine ⟨Fin.cons L F.1, Fin.cons_zero _ _, ?_, ?_⟩
    · rw [← Fin.succ_last, Fin.cons_succ, F.2.2.1]
    · intro j
      refine Fin.cases ?_ (fun i => ?_) j
      · simpa only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, F.2.1] using hLM.down
      · simpa only [Fin.castSucc_succ, Fin.cons_succ] using F.2.2.2 i
  left_inv F := by
    apply Subtype.ext
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · exact F.2.1.symm
    · rfl
  right_inv := by
    rintro ⟨M, hLM, F, hF0, hFU, hFsteps⟩
    subst M
    rfl

private def flagFamilyEquiv {K : Type u} [Field K] {V : Type v}
    [AddCommGroup V] [Module K V] {T : Module.End K V} {m : ℕ}
    (d : Fin m → ℕ) (L U : InvariantSubspace T) :
    FlagFamily d L U ≃ InvariantFlag T (List.ofFn d) L U := by
  induction m generalizing L with
  | zero =>
      rw [List.ofFn_zero]
      change FlagFamily d L U ≃ ULift (PLift (L = U))
      refine ⟨fun F => ⟨⟨F.2.1.symm.trans F.2.2.1⟩⟩,
        fun h => ⟨fun _ => L, rfl, h.down.down, fun i => i.elim0⟩, ?_, ?_⟩
      · intro F
        apply Subtype.ext
        funext i
        rw [Fin.eq_zero i]
        exact F.2.1.symm
      · intro h
        exact Subsingleton.elim _ _
  | succ m ih =>
      rw [List.ofFn_succ]
      exact (flagFamilyCons d L U).trans <| Equiv.sigmaCongrRight fun M =>
        Equiv.prodCongr (Equiv.refl _) (ih (fun i => d i.succ) M)

section

variable {K : Type u} [Field K] {n : ℕ}

private abbrev bottomInvariant (T : Module.End K (Fin n → K)) : InvariantSubspace T :=
  ⟨⊥, fun _ hx => by rw [Submodule.mem_bot] at hx ⊢; rw [hx, map_zero]⟩

private abbrev topInvariant (T : Module.End K (Fin n → K)) : InvariantSubspace T :=
  ⟨⊤, fun _ _ => Submodule.mem_top⟩

private def fixedParabolicFlagEquiv (B : BlockShape n) (c : GeneralLinear n K) :
    MulAction.fixedBy (ParabolicFlag K B) c ≃
      InvariantFlag (c : Matrix (Fin n) (Fin n) K).mulVecLin (List.ofFn B.size)
        (bottomInvariant _) (topInvariant _) := by
  let T := (c : Matrix (Fin n) (Fin n) K).mulVecLin
  refine Equiv.trans ?_ (flagFamilyEquiv B.size (bottomInvariant T) (topInvariant T))
  refine ⟨fun F => ?_, fun F => ?_, ?_, ?_⟩
  · have hfix := (smul_parabolicFlag_eq_iff c F.1).mp F.2
    refine ⟨fun i => ⟨F.1.1 i, hfix i⟩, Subtype.ext ?_, Subtype.ext ?_, fun i => ?_⟩
    · apply Submodule.finrank_eq_zero.mp
      rw [F.1.2.2, Fin.val_zero, flag_zero, finrank_bot]
    · apply Submodule.eq_top_of_finrank_eq
      rw [F.1.2.2, Fin.val_last, flag_length, finrank_top]
    · refine ⟨F.1.2.1 i.castSucc_le_succ, ?_⟩
      rw [F.1.2.2, F.1.2.2, Fin.val_succ, Fin.val_castSucc, parabolicFlagRankStep]
  · let f (i : Fin (B.length + 1)) := (F.1 i).1
    have hmono : Monotone f := Fin.monotone_iff_le_succ.mpr fun i => (F.2.2.2 i).1
    have hrank (i : Fin (B.length + 1)) : finrank K (f i) = finrank K (flag (K := K) B i.val) := by
      induction i using Fin.induction with
      | zero =>
          change finrank K (F.1 0).1 = finrank K (flag (K := K) B 0)
          rw [F.2.1, flag_zero]
      | succ i ih =>
          rw [(F.2.2.2 i).2, ih, Fin.val_succ, Fin.val_castSucc, parabolicFlagRankStep]
    exact ⟨⟨f, hmono, hrank⟩, (smul_parabolicFlag_eq_iff c _).mpr fun i => (F.1 i).2⟩
  · intro F
    rfl
  · intro F
    rfl

private theorem fixedParabolicFlag_card_perm {B C : BlockShape n}
    (h : (List.ofFn B.size).Perm (List.ofFn C.size)) (c : GeneralLinear n K) :
    Nat.card (MulAction.fixedBy (ParabolicFlag K B) c) =
      Nat.card (MulAction.fixedBy (ParabolicFlag K C) c) := by
  obtain ⟨e⟩ := invariantFlagPermutation K (Fin n → K) (c : Matrix (Fin n) (Fin n) K).mulVecLin
    _ _ h (bottomInvariant _) (topInvariant _)
  exact Nat.card_congr ((fixedParabolicFlagEquiv B c).trans (e.trans (fixedParabolicFlagEquiv C c).symm))

private theorem card_fixed_one_mul_card_parabolic (B : BlockShape n) :
    Nat.card (MulAction.fixedBy (ParabolicFlag K B) (1 : GeneralLinear n K)) *
      Nat.card (B.parabolic K) = Nat.card (GeneralLinear n K) := by
  let x := standardParabolicFlag K B
  have hg := parabolicFlagGeometry K n B
  have h : MulAction.orbit (GeneralLinear n K) x =
      MulAction.fixedBy (ParabolicFlag K B) (1 : GeneralLinear n K) := by
    ext F
    simpa only [MulAction.mem_orbit_iff, MulAction.mem_fixedBy, one_smul, iff_true] using hg.1 F
  rw [← hg.2, ← h, ← Nat.card_prod]
  exact Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup (GeneralLinear n K) x)

end

/-- Reordering the blocks preserves the parabolic order and its intersection
size with every conjugacy class over a finite field. -/
def ParabolicIntersectionPermutationStatement : Prop :=
  ∀ (K : Type u) [Field K] [Finite K] (n : ℕ) (B C : BlockShape n),
    (List.ofFn B.size).Perm (List.ofFn C.size) →
    Nat.card (B.parabolic K) = Nat.card (C.parabolic K) ∧
    ∀ c : GeneralLinear n K,
      Nat.card {y : GeneralLinear n K // y ∈ B.parabolic K ∧ IsConj c y} =
        Nat.card {y : GeneralLinear n K // y ∈ C.parabolic K ∧ IsConj c y}

/-- Count by invariant flags and cancel the orders of the relevant stabilizers. -/
theorem parabolicIntersectionPermutation : ParabolicIntersectionPermutationStatement.{u} := by
  intro K _ _ n B C h
  have hpos : 0 < Nat.card (MulAction.fixedBy (ParabolicFlag K C) (1 : GeneralLinear n K)) := by
    let : Nonempty (MulAction.fixedBy (ParabolicFlag K C) (1 : GeneralLinear n K)) :=
      ⟨⟨standardParabolicFlag K C, one_smul _ _⟩⟩
    have surj : Function.Surjective (fun g : GeneralLinear n K => g • standardParabolicFlag K C) :=
      (parabolicFlagGeometry K n C).1
    let : Finite (ParabolicFlag K C) := Finite.of_surjective _ surj
    exact Nat.card_pos
  have heq : Nat.card (B.parabolic K) = Nat.card (C.parabolic K) := by
    have hB := card_fixed_one_mul_card_parabolic (K := K) B
    rw [fixedParabolicFlag_card_perm h] at hB
    exact Nat.mul_left_cancel hpos (hB.trans (card_fixed_one_mul_card_parabolic C).symm)
  refine ⟨heq, fun c => ?_⟩
  have hBg := parabolicFlagGeometry K n B
  have hCg := parabolicFlagGeometry K n C
  have hB := conjugacyIntersectionCount (GeneralLinear n K) (ParabolicFlag K B)
    (standardParabolicFlag K B) c hBg.1
  have hC := conjugacyIntersectionCount (GeneralLinear n K) (ParabolicFlag K C)
    (standardParabolicFlag K C) c hCg.1
  rw [hBg.2, fixedParabolicFlag_card_perm h, heq] at hB
  rw [hCg.2] at hC
  exact Nat.mul_right_cancel Nat.card_pos (hB.symm.trans hC)

end Langlands.BaseChange

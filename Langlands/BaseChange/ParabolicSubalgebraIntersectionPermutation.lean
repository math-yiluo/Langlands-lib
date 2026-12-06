import Langlands.BaseChange.TwistedLocalDescent.ParabolicHaar
import Langlands.BaseChange.ParabolicIntersectionPermutation

/-! # Adjoint orbits meeting permuted standard parabolic subalgebras

For a block shape `B` of `n` and a field `K`, `parabolicSubalgebra K B` is the algebra of block
upper triangular `n × n` matrices over `K`. Over a finite field, reordering the blocks does not
change the number of elements of a given adjoint orbit of `GL_n(K)` lying in this subalgebra.
The proof counts the flags of type `B` stable under a matrix and cancels the orders of the
parabolic subgroup and of the centralizer. See the paired Markdown.
-/

namespace Langlands.BaseChange

universe u v

open GeneralLinear Module ConjugatePairRefinementRankProof
open scoped Matrix

/-- The standard block upper triangular subalgebra of `M_n(K)` attached to a block shape: the
matrices whose entries below the diagonal blocks vanish. -/
def parabolicSubalgebra (K : Type u) [Field K] {n : ℕ} (B : BlockShape n) :
    Set (Matrix (Fin n) (Fin n) K) :=
  (TwistedLocalDescent.parabolicSubalgebra (R := K) B : Set (Matrix (Fin n) (Fin n) K))

namespace ParabolicSubalgebraIntersectionPermutation

/-- Flags of invariant subspaces indexed by `Fin (m + 1)` with prescribed increments. -/
abbrev FlagFamily {K : Type u} [Field K] {V : Type v}
    [AddCommGroup V] [Module K V] {T : Module.End K V} {m : ℕ}
    (d : Fin m → ℕ) (L U : InvariantSubspace T) :=
  {F : Fin (m + 1) → InvariantSubspace T //
    F 0 = L ∧ F (Fin.last m) = U ∧
      ∀ i : Fin m, IsFlagStep (d i) (F i.castSucc).1 (F i.succ).1}

/-- Splitting off the first step of an indexed flag. -/
def flagFamilyCons {K : Type u} [Field K] {V : Type v}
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

/-- Indexed flags are the recursively defined invariant flags. -/
def flagFamilyEquiv {K : Type u} [Field K] {V : Type v}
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

/-- A map whose fibers all have the type `γ` as a model. -/
theorem card_eq_card_mul_of_fiber {α : Type u} {β : Type v} {γ : Type*} (φ : α → β)
    (fiber : ∀ y : β, {a // φ a = y} ≃ γ) : Nat.card α = Nat.card β * Nat.card γ := by
  rw [← Nat.card_prod]
  exact Nat.card_congr ((Equiv.sigmaFiberEquiv φ).symm.trans (Equiv.sigmaEquivProdOfEquiv fiber))

section

variable {K : Type u} [Field K] {n : ℕ}

/-- The zero subspace, invariant under every endomorphism. -/
abbrev bottomInvariant (T : Module.End K (Fin n → K)) : InvariantSubspace T :=
  ⟨⊥, fun _ hx => by rw [Submodule.mem_bot] at hx ⊢; rw [hx, map_zero]⟩

/-- The whole space, invariant under every endomorphism. -/
abbrev topInvariant (T : Module.End K (Fin n → K)) : InvariantSubspace T :=
  ⟨⊤, fun _ _ => Submodule.mem_top⟩

/-- A matrix stabilizes a flag when it maps every step of the flag into itself. -/
def Stabilizes {B : BlockShape n} (Y : Matrix (Fin n) (Fin n) K) (F : ParabolicFlag K B) :
    Prop :=
  ∀ i, ∀ x ∈ F.1 i, Y *ᵥ x ∈ F.1 i

theorem mem_smul_iff {B : BlockShape n} (g : GeneralLinear n K) (F : ParabolicFlag K B)
    (i : Fin (B.length + 1)) (v : Fin n → K) :
    v ∈ (g • F).1 i ↔ ∃ w ∈ F.1 i, (g : Matrix (Fin n) (Fin n) K) *ᵥ w = v :=
  Iff.rfl

/-- Conjugation `Y ↦ g Y g⁻¹` of matrices by an invertible matrix. -/
def conj (g : GeneralLinear n K) (Y : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  (g : Matrix (Fin n) (Fin n) K) * Y * ((g⁻¹ : GeneralLinear n K) : Matrix (Fin n) (Fin n) K)

theorem conj_one (Y : Matrix (Fin n) (Fin n) K) : conj 1 Y = Y := by
  simp [conj]

theorem conj_mul (g h : GeneralLinear n K) (Y : Matrix (Fin n) (Fin n) K) :
    conj (g * h) Y = conj g (conj h Y) := by
  simp only [conj, mul_inv_rev, Units.val_mul, Matrix.mul_assoc]

theorem conj_inv_conj (g : GeneralLinear n K) (Y : Matrix (Fin n) (Fin n) K) :
    conj g⁻¹ (conj g Y) = Y := by
  rw [← conj_mul, inv_mul_cancel, conj_one]

/-- `Y` stabilizes `g • F` exactly when `g⁻¹ Y g` stabilizes `F`. -/
theorem stabilizes_smul_iff {B : BlockShape n} (Y : Matrix (Fin n) (Fin n) K)
    (g : GeneralLinear n K) (F : ParabolicFlag K B) :
    Stabilizes Y (g • F) ↔ Stabilizes (conj g⁻¹ Y) F := by
  have hinv : ((g⁻¹ : GeneralLinear n K) : Matrix (Fin n) (Fin n) K) *
      (g : Matrix (Fin n) (Fin n) K) = 1 := Units.inv_mul g
  have hinv' : (g : Matrix (Fin n) (Fin n) K) *
      ((g⁻¹ : GeneralLinear n K) : Matrix (Fin n) (Fin n) K) = 1 := Units.mul_inv g
  have hc : conj g⁻¹ Y =
      ((g⁻¹ : GeneralLinear n K) : Matrix (Fin n) (Fin n) K) * Y * (g : Matrix (Fin n) (Fin n) K) := by
    rw [conj, inv_inv]
  rw [hc]
  constructor
  · intro h i w hw
    have hgw : (g : Matrix (Fin n) (Fin n) K) *ᵥ w ∈ (g • F).1 i :=
      (mem_smul_iff g F i _).mpr ⟨w, hw, rfl⟩
    obtain ⟨w', hw', he⟩ := (mem_smul_iff g F i _).mp (h i _ hgw)
    have : (((g⁻¹ : GeneralLinear n K) : Matrix (Fin n) (Fin n) K) * Y * (g : Matrix (Fin n) (Fin n) K)) *ᵥ w = w' := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← he, Matrix.mulVec_mulVec, hinv,
        Matrix.one_mulVec]
    rw [this]
    exact hw'
  · intro h i v hv
    obtain ⟨w, hw, rfl⟩ := (mem_smul_iff g F i v).mp hv
    refine (mem_smul_iff g F i _).mpr ⟨(((g⁻¹ : GeneralLinear n K) : Matrix (Fin n) (Fin n) K) * Y * (g : Matrix (Fin n) (Fin n) K)) *ᵥ w, h i w hw, ?_⟩
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hinv', Matrix.one_mul,
      Matrix.mulVec_mulVec]

/-- A matrix stabilizes the standard flag of `B` exactly when it lies in the standard parabolic
subalgebra. -/
theorem stabilizes_standard_iff (B : BlockShape n) (Y : Matrix (Fin n) (Fin n) K) :
    Stabilizes Y (standardParabolicFlag K B) ↔ Y ∈ parabolicSubalgebra K B := by
  constructor
  · intro h x y hxy
    have hm : (B.coordinateBlock y : ℕ) + 1 < B.length + 1 :=
      Nat.succ_lt_succ (B.coordinateBlock y).isLt
    have hv := h ⟨_, hm⟩ _ (single_mem_flag B (Nat.lt_succ_self (B.coordinateBlock y : ℕ)))
    have hx := hv x (by rw [Fin.lt_def] at hxy; exact hxy)
    simpa [Matrix.mulVec_single] using hx
  · intro hY i v hv x hx
    simp only [Matrix.mulVec, dotProduct]
    apply Finset.sum_eq_zero
    intro y _
    by_cases hy : i.val ≤ (B.coordinateBlock y : ℕ)
    · rw [hv y hy, mul_zero]
    · have hxy : B.coordinateBlock y < B.coordinateBlock x := by
        rw [Fin.lt_def]
        change i.val ≤ (B.coordinateBlock x : ℕ) at hx
        omega
      rw [hY hxy, zero_mul]

/-- Flags of type `B` stabilized by `Y` are the invariant flags of `Y` with the block sizes of
`B` as increments. -/
def stabilizedFlagEquiv (B : BlockShape n) (Y : Matrix (Fin n) (Fin n) K) :
    {F : ParabolicFlag K B // Stabilizes Y F} ≃
      InvariantFlag Y.mulVecLin (List.ofFn B.size) (bottomInvariant _) (topInvariant _) := by
  let T := Y.mulVecLin
  refine Equiv.trans ?_ (flagFamilyEquiv B.size (bottomInvariant T) (topInvariant T))
  refine ⟨fun F => ?_, fun F => ?_, ?_, ?_⟩
  · refine ⟨fun i => ⟨F.1.1 i, F.2 i⟩, Subtype.ext ?_, Subtype.ext ?_, fun i => ?_⟩
    · apply Submodule.finrank_eq_zero.mp
      rw [F.1.2.2, Fin.val_zero, flag_zero, finrank_bot]
    · apply Submodule.eq_top_of_finrank_eq
      rw [F.1.2.2, Fin.val_last, flag_length, finrank_top]
    · refine ⟨F.1.2.1 i.castSucc_le_succ, ?_⟩
      rw [F.1.2.2, F.1.2.2, Fin.val_succ, Fin.val_castSucc, parabolicFlagRankStep]
  · let f (i : Fin (B.length + 1)) := (F.1 i).1
    have hmono : Monotone f := Fin.monotone_iff_le_succ.mpr fun i => (F.2.2.2 i).1
    have hrank (i : Fin (B.length + 1)) :
        finrank K (f i) = finrank K (flag (K := K) B i.val) := by
      induction i using Fin.induction with
      | zero =>
          change finrank K (F.1 0).1 = finrank K (flag (K := K) B 0)
          rw [F.2.1, flag_zero]
      | succ i ih =>
          rw [(F.2.2.2 i).2, ih, Fin.val_succ, Fin.val_castSucc, parabolicFlagRankStep]
    exact ⟨⟨f, hmono, hrank⟩, fun i => (F.1 i).2⟩
  · intro F
    rfl
  · intro F
    rfl

/-- The number of flags of type `B` stabilized by `Y` depends only on the multiset of block
sizes. -/
theorem card_stabilized_perm {B C : BlockShape n}
    (h : (List.ofFn B.size).Perm (List.ofFn C.size)) (Y : Matrix (Fin n) (Fin n) K) :
    Nat.card {F : ParabolicFlag K B // Stabilizes Y F} =
      Nat.card {F : ParabolicFlag K C // Stabilizes Y F} := by
  obtain ⟨e⟩ := invariantFlagPermutation K (Fin n → K) Y.mulVecLin _ _ h
    (bottomInvariant _) (topInvariant _)
  exact Nat.card_congr ((stabilizedFlagEquiv B Y).trans (e.trans (stabilizedFlagEquiv C Y).symm))

/-- Double counting of the elements `g` such that `Y` stabilizes `g • F₀`: by the flag `g • F₀`
and by the conjugate `g⁻¹ Y g`. -/
theorem card_stabilized_mul_card_parabolic (B : BlockShape n) (Y : Matrix (Fin n) (Fin n) K) :
    Nat.card {F : ParabolicFlag K B // Stabilizes Y F} * Nat.card (B.parabolic K) =
      Nat.card {Z : Matrix (Fin n) (Fin n) K // Z ∈ parabolicSubalgebra K B ∧
          ∃ g : GeneralLinear n K, conj g Y = Z} *
        Nat.card {c : GeneralLinear n K // conj c Y = Y} := by
  classical
  set F₀ := standardParabolicFlag K B
  have hgeo := parabolicFlagGeometry K n B
  let A := {a : GeneralLinear n K // Stabilizes Y (a • F₀)}
  -- first count, by the flag
  have h1 : Nat.card A = Nat.card {F : ParabolicFlag K B // Stabilizes Y F} *
      Nat.card (B.parabolic K) := by
    refine card_eq_card_mul_of_fiber (fun a : A => (⟨a.1 • F₀, a.2⟩ :
      {F : ParabolicFlag K B // Stabilizes Y F})) fun F => ?_
    let b := Classical.choose (hgeo.1 F.1)
    have hb : b • F₀ = F.1 := Classical.choose_spec (hgeo.1 F.1)
    have hstab (k : GeneralLinear n K) : k ∈ B.parabolic K ↔ k • F₀ = F₀ := by
      rw [← hgeo.2, MulAction.mem_stabilizer_iff]
    refine ⟨fun a => ⟨b⁻¹ * a.1.1, (hstab _).mpr ?_⟩, fun k => ?_, ?_, ?_⟩
    · have ha : a.1.1 • F₀ = F.1 := congrArg Subtype.val a.2
      rw [mul_smul, ha, ← hb, inv_smul_smul]
    · have hk : (b * k.1) • F₀ = F.1 := by
        rw [mul_smul, (hstab _).mp k.2, hb]
      exact ⟨⟨b * k.1, hk.symm ▸ F.2⟩, Subtype.ext hk⟩
    · intro a
      exact Subtype.ext (Subtype.ext (mul_inv_cancel_left b a.1.1))
    · intro k
      exact Subtype.ext (inv_mul_cancel_left b k.1)
  -- second count, by the conjugate
  have h2 : Nat.card A = Nat.card {Z : Matrix (Fin n) (Fin n) K // Z ∈ parabolicSubalgebra K B ∧
          ∃ g : GeneralLinear n K, conj g Y = Z} *
        Nat.card {c : GeneralLinear n K // conj c Y = Y} := by
    refine card_eq_card_mul_of_fiber (fun a : A => ⟨conj a.1⁻¹ Y,
        (stabilizes_standard_iff B _).mp ((stabilizes_smul_iff Y a.1 F₀).mp a.2),
        ⟨a.1⁻¹, rfl⟩⟩) fun Z => ?_
    let b := Classical.choose Z.2.2
    have hb : conj b Y = Z.1 := Classical.choose_spec Z.2.2
    refine ⟨fun a => ⟨b⁻¹ * a.1.1⁻¹, ?_⟩, fun c => ⟨⟨(b * c.1)⁻¹, ?_⟩, ?_⟩, ?_, ?_⟩
    · have ha : conj a.1.1⁻¹ Y = Z.1 := congrArg Subtype.val a.2
      rw [conj_mul, ha, ← hb, conj_inv_conj]
    · rw [stabilizes_smul_iff, stabilizes_standard_iff, inv_inv, conj_mul, c.2, hb]
      exact Z.2.1
    · apply Subtype.ext
      change conj (b * c.1)⁻¹⁻¹ Y = Z.1
      rw [inv_inv, conj_mul, c.2, hb]
    · intro a
      apply Subtype.ext
      apply Subtype.ext
      change (b * (b⁻¹ * a.1.1⁻¹))⁻¹ = a.1.1
      rw [mul_inv_cancel_left, inv_inv]
    · intro c
      apply Subtype.ext
      change b⁻¹ * (b * c.1)⁻¹⁻¹ = c.1
      rw [inv_inv, inv_mul_cancel_left]
  rw [← h1, h2]

end

end ParabolicSubalgebraIntersectionPermutation

open ParabolicSubalgebraIntersectionPermutation

/-- Over a finite field, reordering the blocks of a block shape does not change the number of
elements of an adjoint orbit of `GL_n(K)` lying in the standard parabolic subalgebra. -/
def ParabolicSubalgebraIntersectionPermutationStatement : Prop :=
  ∀ (K : Type u) [Field K] [Finite K] (n : ℕ) (B C : BlockShape n),
    (List.ofFn B.size).Perm (List.ofFn C.size) →
    ∀ X : Matrix (Fin n) (Fin n) K,
      Nat.card {Y : Matrix (Fin n) (Fin n) K // Y ∈ parabolicSubalgebra K B ∧
          ∃ g : GeneralLinear n K, (g : Matrix (Fin n) (Fin n) K) * X *
            ((g⁻¹ : GeneralLinear n K) : Matrix (Fin n) (Fin n) K) = Y} =
        Nat.card {Y : Matrix (Fin n) (Fin n) K // Y ∈ parabolicSubalgebra K C ∧
          ∃ g : GeneralLinear n K, (g : Matrix (Fin n) (Fin n) K) * X *
            ((g⁻¹ : GeneralLinear n K) : Matrix (Fin n) (Fin n) K) = Y}

/-- Count stabilized flags, which depend only on the multiset of block sizes, and cancel the
orders of the parabolic subgroups and of the centralizer. -/
theorem parabolicSubalgebraIntersectionPermutation :
    ParabolicSubalgebraIntersectionPermutationStatement.{u} := by
  intro K _ _ n B C h X
  have hB := card_stabilized_mul_card_parabolic B X
  have hC := card_stabilized_mul_card_parabolic C X
  rw [card_stabilized_perm h, (parabolicIntersectionPermutation K n B C h).1] at hB
  have hpos : 0 < Nat.card {c : GeneralLinear n K // conj c X = X} := by
    have : Nonempty {c : GeneralLinear n K // conj c X = X} := ⟨⟨1, conj_one X⟩⟩
    exact Nat.card_pos
  exact Nat.mul_right_cancel hpos (hB.symm.trans hC)

end Langlands.BaseChange

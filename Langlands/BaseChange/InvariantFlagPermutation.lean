import Langlands.BaseChange.InvariantSubspaceInterval

namespace Langlands.BaseChange

universe u v

open Module

/-- Subspaces preserved by the given endomorphism. -/
abbrev InvariantSubspace {K : Type u} [Field K] {V : Type v}
    [AddCommGroup V] [Module K V] (T : Module.End K V) :=
  {W : Submodule K V // ∀ x ∈ W, T x ∈ W}

/-- Nested subspaces with the specified dimension increment. -/
def IsFlagStep {K : Type u} [Field K] {V : Type v}
    [AddCommGroup V] [Module K V] (d : ℕ) (L U : Submodule K V) : Prop :=
  L ≤ U ∧ finrank K U = finrank K L + d

/-- Flags of invariant subspaces between fixed endpoints, indexed by successive
dimension increments. -/
def InvariantFlag {K : Type u} [Field K] {V : Type v}
    [AddCommGroup V] [Module K V] (T : Module.End K V) :
    List ℕ → InvariantSubspace T → InvariantSubspace T → Type v
  | [], L, U => ULift (PLift (L = U))
  | d :: ds, L, U =>
      Σ M : InvariantSubspace T, PLift (IsFlagStep d L.1 M.1) × InvariantFlag T ds M U

section

variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {T : Module.End K V}

private abbrev FlagMiddle (L U : InvariantSubspace T) (a b : ℕ) :=
  {M : InvariantSubspace T // IsFlagStep a L.1 M.1 ∧ IsFlagStep b M.1 U.1}

private def flagMiddleEquivInterval (L U : InvariantSubspace T) (a b : ℕ)
    (hdim : finrank K U.1 = finrank K L.1 + a + b) :
    FlagMiddle L U a b ≃ InvariantSubspaceInterval T L.1 U.1 a where
  toFun M := ⟨M.1.1, M.2.1.1, M.2.2.1, M.1.2, M.2.1.2⟩
  invFun M := by
    refine ⟨⟨M.1, M.2.2.2.1⟩, ⟨M.2.1, M.2.2.2.2⟩, M.2.2.1, ?_⟩
    rw [M.2.2.2.2, hdim]
  left_inv M := Subtype.ext (Subtype.ext rfl)
  right_inv M := Subtype.ext rfl

private noncomputable def flagMiddleSwap (L U : InvariantSubspace T) (a b : ℕ) :
    FlagMiddle L U a b ≃ FlagMiddle L U b a := by
  by_cases h : L.1 ≤ U.1 ∧ finrank K U.1 = finrank K L.1 + a + b
  · have hdim' : finrank K U.1 = finrank K L.1 + b + a := by rw [h.2, add_right_comm]
    let e := Classical.choice (invariantSubspaceInterval K V T L.1 U.1 a b h.1 L.2 U.2 h.2)
    exact (flagMiddleEquivInterval L U a b h.2).trans
      (e.trans (flagMiddleEquivInterval L U b a hdim').symm)
  · letI : IsEmpty (FlagMiddle L U a b) := ⟨fun M =>
      h ⟨M.2.1.1.trans M.2.2.1, M.2.2.2.trans (by rw [M.2.1.2])⟩⟩
    letI : IsEmpty (FlagMiddle L U b a) := ⟨fun M =>
      h ⟨M.2.1.1.trans M.2.2.1, M.2.2.2.trans (by rw [M.2.1.2, add_right_comm])⟩⟩
    exact Equiv.equivOfIsEmpty _ _

private def flagSplitTwo (L U : InvariantSubspace T) (a b : ℕ) (ds : List ℕ) :
    InvariantFlag T (a :: b :: ds) L U ≃
      (Σ N : InvariantSubspace T, FlagMiddle L N a b × InvariantFlag T ds N U) where
  toFun := fun ⟨M, ⟨hLM⟩, N, ⟨hMN⟩, tail⟩ => ⟨N, ⟨M, hLM, hMN⟩, tail⟩
  invFun := fun ⟨N, ⟨M, hLM, hMN⟩, tail⟩ => ⟨M, ⟨hLM⟩, N, ⟨hMN⟩, tail⟩
  left_inv := by rintro ⟨M, ⟨hLM⟩, N, ⟨hMN⟩, tail⟩; rfl
  right_inv := by rintro ⟨N, ⟨M, hLM, hMN⟩, tail⟩; rfl

private noncomputable def invariantFlagSwap (L U : InvariantSubspace T)
    (a b : ℕ) (ds : List ℕ) :
    InvariantFlag T (a :: b :: ds) L U ≃ InvariantFlag T (b :: a :: ds) L U :=
  (flagSplitTwo L U a b ds).trans <|
    (Equiv.sigmaCongrRight fun N => Equiv.prodCongr (flagMiddleSwap L N a b) (Equiv.refl _)).trans
      (flagSplitTwo L U b a ds).symm

end

/-- Permuting the successive dimension increments preserves the invariant flags
up to bijection. -/
def InvariantFlagPermutationStatement : Prop :=
  ∀ (K : Type u) [Field K] (V : Type v) [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (T : Module.End K V) (ds es : List ℕ),
    ds.Perm es → ∀ L U : InvariantSubspace T,
      Nonempty (InvariantFlag T ds L U ≃ InvariantFlag T es L U)

/-- Each adjacent swap replaces only its intervening invariant subspace. -/
theorem invariantFlagPermutation : InvariantFlagPermutationStatement.{u, v} := by
  intro K _ V _ _ _ T ds es h
  induction h with
  | nil => intro L U; exact ⟨Equiv.refl _⟩
  | cons d _ ih =>
      intro L U
      refine ⟨?_⟩
      exact Equiv.sigmaCongrRight fun M =>
        Equiv.prodCongr (Equiv.refl _) (Classical.choice (ih M U))
  | swap a b ds =>
      intro L U
      exact ⟨invariantFlagSwap L U b a ds⟩
  | trans _ _ ih₁ ih₂ =>
      intro L U
      obtain ⟨e₁⟩ := ih₁ L U
      obtain ⟨e₂⟩ := ih₂ L U
      exact ⟨e₁.trans e₂⟩

end Langlands.BaseChange

import Mathlib.Algebra.Group.Action.End
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.SetTheory.Cardinal.Finite

/-! # The Weyl coset count for the Harris signatures -/

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzReal

variable {I : Type*} {n : ℕ}

private abbrev harrisWeylAction (d : I) (n : ℕ) :
    MulAction (I → Equiv.Perm (Fin n)) (Fin n) :=
  MulAction.compHom (Fin n) (Pi.evalMonoidHom (fun _ : I => Equiv.Perm (Fin n)) d)

/-- In permutation coordinates the signature blocks leave only one constraint:
the permutation at the distinguished place fixes its negative coordinate. -/
def harrisSignatureWeylSubgroup (d : I) (hn : 0 < n) :
    Subgroup (I → Equiv.Perm (Fin n)) :=
  let : MulAction (I → Equiv.Perm (Fin n)) (Fin n) := harrisWeylAction d n
  MulAction.stabilizer _ (⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ : Fin n)

/-- The permutation-coordinate model of the real Weyl group cosets
`W_ℝ \ W_ℂ`, using right cosets as in the Harish-Chandra parametrization. -/
abbrev HarrisWeylQuotient (d : I) (hn : 0 < n) :=
  Quotient (QuotientGroup.rightRel (harrisSignatureWeylSubgroup d hn))

/-- A family of permutations preserves the Harris signature blocks exactly when
it is in the signature subgroup. -/
theorem mem_harrisSignatureWeylSubgroup_iff (d : I) [DecidableEq I] (hn : 0 < n)
    (w : I → Equiv.Perm (Fin n)) :
    w ∈ harrisSignatureWeylSubgroup d hn ↔
      ∀ τ i, ((w τ i).val < (if τ = d then n - 1 else n)) ↔
        i.val < (if τ = d then n - 1 else n) := by
  let j : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
  change w d j = j ↔ _
  have isNegative (i : Fin n) : ¬ i.val < n - 1 ↔ i = j := by
    constructor
    · intro hi
      apply Fin.ext
      change i.val = n - 1
      have := i.isLt
      omega
    · rintro rfl
      exact Nat.lt_irrefl _
  constructor
  · intro hw τ i
    by_cases hτ : τ = d
    · subst τ
      rw [ite_eq_left (show d = d from rfl)]
      have hfix : w d i = j ↔ i = j :=
        ⟨fun h => (w d).injective (h.trans hw.symm), fun h => h ▸ hw⟩
      simpa only [not_not] using
        not_congr ((isNegative (w d i)).trans (hfix.trans (isNegative i).symm))
    · simp [hτ, (w τ i).isLt, i.isLt]
  · intro hw
    apply (isNegative (w d j)).mp
    specialize hw d j
    rw [ite_eq_left (show d = d from rfl)] at hw
    intro h
    exact Nat.lt_irrefl j.val (hw.mp h)

/-- The Harris Weyl coset type has cardinality `n`. -/
def HarrisWeylQuotientCardStatement (d : I) (hn : 0 < n) : Prop :=
  Nat.card (HarrisWeylQuotient d hn) = n

theorem harrisWeylQuotientCard (d : I) (hn : 0 < n) :
    HarrisWeylQuotientCardStatement d hn := by
  let : MulAction (I → Equiv.Perm (Fin n)) (Fin n) := harrisWeylAction d n
  let j : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
  have hOrbit (i : Fin n) : i ∈ MulAction.orbit (I → Equiv.Perm (Fin n)) j :=
    ⟨fun _ => Equiv.swap j i, Equiv.swap_apply_left j i⟩
  let cosetsToOrbit :=
    (QuotientGroup.quotientRightRelEquivQuotientLeftRel
      (harrisSignatureWeylSubgroup d hn)).trans
      (MulAction.orbitEquivQuotientStabilizer (I → Equiv.Perm (Fin n)) j).symm
  exact (Nat.card_congr (cosetsToOrbit.trans (Equiv.subtypeUnivEquiv hOrbit))).trans
    (Nat.card_fin n)

end Langlands.Shimura.KottwitzReal

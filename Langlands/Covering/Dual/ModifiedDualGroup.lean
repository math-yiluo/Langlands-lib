import Langlands.Covering.Dual.ModifiedRootDatum
import Langlands.GroupScheme.SplitExistence.BasedChevalleyPinning

/-! # The pinned split dual group of the modified covering root datum

The dual of the modified root datum `modifiedRootDatum P Q n hn hQ` has character lattice the
congruence lattice `Y_{Q,n}`, roots the scaled coroots `nᵢ αᵢ∨` and coroots the divided roots
`αᵢ / nᵢ`. Over any field `k`, `modifiedDualGroup` is the Chevalley group chosen for this dual
datum and the base induced by a base `b` of `P`. `modifiedDualPinning` is its pinning on the
split maximal torus `D(Y_{Q,n})`. The module identifies the pinning's root datum with the dual
modified datum, on the original root indices, and shows that its simple indices are those of
`b`. Over `ℂ` this is the dual group of Gan–Gao §5.1 and Weissman §1.4. -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Module
open Langlands.Covering.BrylinskiDeligne
open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence
open Langlands.GroupScheme.SplitExistence.ChevalleyData

namespace Langlands.Covering.Dual

variable {ι X Y : Type u} [AddCommGroup X] [AddCommGroup Y]
variable (P : RootDatum ι X Y) (Q : QuadraticForm ℤ Y) (n : ℕ) (hn : 0 < n)
  (hQ : ∀ (i : ι) (y : Y), Q (P.coreflection i y) = Q y)
variable [Finite ι] [P.IsReduced] [Module.Finite ℤ Y]

section Datum

/-- The dual of the modified root datum: its character lattice is the congruence lattice
`Y_{Q,n}`, its cocharacter lattice is the integral dual of `Y_{Q,n}`, and at every original
root index its root is the scaled coroot `nᵢ αᵢ∨` and its coroot is the divided root `αᵢ / nᵢ`. -/
abbrev dualModifiedRootDatum :
    RootDatum ι (congruenceLattice Q.polarBilin n) (Dual ℤ (congruenceLattice Q.polarBilin n)) :=
  (modifiedRootDatum P Q n hn hQ).flip

theorem dualModifiedRootDatum_root (i : ι) :
    (dualModifiedRootDatum P Q n hn hQ).root i = modifiedCoroot P Q n hn hQ i :=
  rfl

theorem dualModifiedRootDatum_coroot (i : ι) :
    (dualModifiedRootDatum P Q n hn hQ).coroot i = modifiedRoot P Q n hn hQ i :=
  rfl

instance dualModifiedRootDatum_isReduced : (dualModifiedRootDatum P Q n hn hQ).IsReduced := by
  have := free_congruenceLattice P Q n
  infer_instance

variable (b : P.Base)

/-- The base of the dual modified datum induced by a base `b` of the original datum: its simple
roots are the scaled simple coroots `nᵢ αᵢ∨` and its simple coroots are the divided simple roots
`αᵢ / nᵢ`, for the simple indices of `b`. -/
abbrev dualModifiedBase : (dualModifiedRootDatum P Q n hn hQ).Base :=
  (modifiedBase P Q n hn hQ b).flip

theorem dualModifiedBase_support : (dualModifiedBase P Q n hn hQ b).support = b.support :=
  rfl

end Datum

section Group

variable (b : P.Base) (k : Type u) [Field k]

/-- The split connected reductive group over `k` attached to the dual of the modified root
datum and the base induced by `b`: the Chevalley group chosen for this based datum. -/
abbrev modifiedDualGroup : GroupScheme (Spec (CommRingCat.of k)) :=
  basedGroup k (dualModifiedRootDatum P Q n hn hQ) (dualModifiedBase P Q n hn hQ b)

/-- The pinning of the dual group on its split maximal torus `D(Y_{Q,n})`. -/
abbrev modifiedDualPinning : SplitPinning (modifiedDualGroup P Q n hn hQ b k) :=
  haveI := free_congruenceLattice P Q n
  basedPinning k (dualModifiedRootDatum P Q n hn hQ) (dualModifiedBase P Q n hn hQ b)

/-- The pinned torus is the split torus `D(Y_{Q,n})` with character lattice `Y_{Q,n}`. -/
theorem modifiedDualPinning_torus :
    (modifiedDualPinning P Q n hn hQ b k).torus =
      Diagonalizable.groupScheme (CommRingCat.of k) (congruenceLattice Q.polarBilin n) :=
  rfl

theorem modifiedDualPinning_rootIndex : (modifiedDualPinning P Q n hn hQ b k).rootIndex = ι :=
  rfl

/-- The root of the dual group at an original index is the character of `D(Y_{Q,n})` given by
the scaled coroot `nᵢ αᵢ∨ ∈ Y_{Q,n}`. -/
theorem modifiedDualPinning_root (i : ι) :
    (modifiedDualPinning P Q n hn hQ b k).rootDatum.root i =
      charOf k (modifiedCoroot P Q n hn hQ i) :=
  haveI := free_congruenceLattice P Q n
  ChevGroup.splitPinning_root _ i

/-- The coroot of the dual group at an original index pairs with the character of each
`y ∈ Y_{Q,n}` by the divided root `αᵢ / nᵢ`. -/
theorem latticePairing_charOf_modifiedDualPinning_coroot (i : ι)
    (y : congruenceLattice Q.polarBilin n) :
    latticePairing (Tk (X := congruenceLattice Q.polarBilin n) k) (charOf k y)
        ((modifiedDualPinning P Q n hn hQ b k).rootDatum.coroot i) =
      modifiedRoot P Q n hn hQ i y := by
  have := free_congruenceLattice P Q n
  exact latticePairing_charOf_cocharEquiv k (dualModifiedRootDatum P Q n hn hQ) y
    (modifiedRoot P Q n hn hQ i)

/-- The simple indices of the pinning are the simple indices of `b`. -/
theorem modifiedDualPinning_base_support :
    (modifiedDualPinning P Q n hn hQ b k).base.support = b.support :=
  haveI := free_congruenceLattice P Q n
  ChevGroup.splitPinning_base_support _

theorem modifiedDualPinning_simple_iff (i : ι) :
    i ∈ (modifiedDualPinning P Q n hn hQ b k).base.support ↔ i ∈ b.support := by
  rw [modifiedDualPinning_base_support]

/-- The identification of the actual root datum of the pinning with the dual of the modified
root datum, on the same root indices. -/
def modifiedDualPinningEquiv :
    RootPairing.Equiv (modifiedDualPinning P Q n hn hQ b k).rootDatum
      (dualModifiedRootDatum P Q n hn hQ) :=
  haveI := free_congruenceLattice P Q n
  ChevGroup.splitPinningEquiv _

@[simp]
theorem modifiedDualPinningEquiv_indexEquiv (i : ι) :
    (modifiedDualPinningEquiv P Q n hn hQ b k).indexEquiv i = i :=
  rfl

/-- The identification sends the character of `y ∈ Y_{Q,n}` to `y`. -/
@[simp]
theorem modifiedDualPinningEquiv_weightMap_charOf (y : congruenceLattice Q.polarBilin n) :
    (modifiedDualPinningEquiv P Q n hn hQ b k).weightMap (charOf k y) = y :=
  have := free_congruenceLattice P Q n
  ChevGroup.splitPinningEquiv_weightMap_charOf _ y

/-- Under the identification, the base of the pinning is the base induced by `b`. -/
theorem modifiedDualPinning_base_map :
    (modifiedDualPinning P Q n hn hQ b k).base.map (modifiedDualPinningEquiv P Q n hn hQ b k) =
      dualModifiedBase P Q n hn hQ b :=
  have := free_congruenceLattice P Q n
  ChevGroup.splitPinning_base_map _

end Group

end Langlands.Covering.Dual

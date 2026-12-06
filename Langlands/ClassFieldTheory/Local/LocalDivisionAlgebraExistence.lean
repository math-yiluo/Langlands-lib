import Langlands.ClassFieldTheory.Local.BrauerInvariantRepresentative
import Langlands.Shimura.Unitary.DivisionFromBrauerOrder

/-!
# Central division algebras of every degree over a local field

Over a nonarchimedean local field `F`, for every positive integer `n` there is a central
division algebra of dimension `n ^ 2` over `F`: the central simple algebra of dimension `n ^ 2`
whose local Brauer invariant is `1 / n` has Brauer class of order `n`, equal to its reduced
degree, so it is a division algebra.
-/

noncomputable section

namespace Langlands.ClassFieldTheory.Local

open Langlands.Brauer Langlands.CentralSimple

universe u

/-- Over a nonarchimedean local field `F`, for every positive integer `n` there is a central
division algebra over `F` of dimension `n ^ 2`. -/
theorem exists_centralDivisionAlgebra_finrank_eq_sq
    (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {n : ℕ} (hn : 0 < n) :
    ∃ (D : Type u) (_ : DivisionRing D) (_ : Algebra F D),
      FiniteDimensional F D ∧ Algebra.IsCentral F D ∧ Module.finrank F D = n ^ 2 := by
  let x := denominatorEquiv n hn 1
  let B := csaOfInvariant F hn x
  have hdim : Module.finrank F B = n * n := finrank_csaOfInvariant F hn x
  have hdegree : reducedDegree F B = n :=
    Nat.mul_self_inj.mp ((finrank_eq_reducedDegree_mul_self F B).symm.trans hdim)
  have horder : addOrderOf (classOf B) = reducedDegree F B := by
    rw [hdegree, ← (localBrauerInvariant F).addOrderOf_eq, localBrauerInvariant_csaOfInvariant]
    exact (addOrderOf_injective (denominatorSubgroup n).subtype Subtype.val_injective x).trans
      (((denominatorEquiv n hn).addOrderOf_eq 1).trans (ZMod.addOrderOf_one n))
  let := divisionRingOfOrderEqReducedDegree B horder
  exact ⟨B, inferInstance, inferInstance, inferInstance, inferInstance,
    by simpa only [sq] using hdim⟩

end Langlands.ClassFieldTheory.Local

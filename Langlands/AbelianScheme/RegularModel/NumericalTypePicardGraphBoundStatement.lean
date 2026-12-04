import Langlands.AbelianScheme.RegularModel.NumericalType
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-! # The cycle rank bound for torsion of a numerical Picard group -/

namespace Langlands.AbelianScheme

/-- If `ℓ` is prime to the multiplicities and nonzero off-diagonal entries of a numerical
type, then its `ℓ`-torsion in the numerical Picard group has dimension bounded by the
cycle rank of the intersection graph (Stacks Project, Semistable Reduction, Lemmas 2.6
and 4.3). -/
def NumericalTypePicardGraphBoundStatement : Prop :=
  ∀ (T : NumericalType) (ℓ : ℕ) [Fact ℓ.Prime],
    (∀ i, (T.multiplicity i : ZMod ℓ) ≠ 0) →
    (∀ i j, i ≠ j → 0 < T.intersection i j → (T.intersection i j : ZMod ℓ) ≠ 0) →
      let V := AddSubgroup.torsionBy T.Pic (ℓ : ℤ)
      letI : Module (ZMod ℓ) V := AddSubgroup.torsionBy.zmodModule
      Module.Finite (ZMod ℓ) V ∧ Module.finrank (ZMod ℓ) V ≤ T.topologicalGenus

end Langlands.AbelianScheme

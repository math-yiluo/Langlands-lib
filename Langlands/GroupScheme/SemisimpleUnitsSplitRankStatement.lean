import Langlands.GroupScheme.Rational.SplitTorus
import Langlands.GroupScheme.AffinePoints
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.SimpleModule.Basic

/-! # The split rank of the unit group of a semisimple algebra -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj

namespace Langlands.GroupScheme

universe u v

/-- **The split rank of the units of a semisimple algebra.** Let `A` be a finite-dimensional
semisimple algebra over a field `k` of characteristic zero, and let `G` be an affine group
scheme over `k` whose points over every commutative `k`-algebra `R` are the units of `R ⊗[k] A`,
naturally in `R`. Then the split rank of `G` is the length of `A` as a module over itself. For
`A ≅ ∏ M_{m_i}(D_i)` with division algebras `D_i`, both are `∑ m_i`. -/
def SemisimpleUnitsSplitRankStatement : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (A : Type v) [Ring A] [Algebra k A]
    [FiniteDimensional k A] [IsSemisimpleRing A]
    (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffine G.X.left]
    (e : ∀ R : CommAlgCat.{u} (CommRingCat.of k), G.affinePoints R ≃* (R ⊗[k] A)ˣ),
    (∀ {R R' : CommAlgCat.{u} (CommRingCat.of k)} (f : R ⟶ R') (z : G.affinePoints R),
      e R' (G.affinePointMap f z) =
        Units.map (Algebra.TensorProduct.map f.hom (AlgHom.id k A)).toMonoidHom (e R z)) →
    splitRank G = Module.length A A

end Langlands.GroupScheme

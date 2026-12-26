import Langlands.GroupScheme.Reductive.Basic
import Langlands.GroupScheme.Torus.Maximal
import Langlands.GroupScheme.AffinePoints
import Mathlib.FieldTheory.SeparableClosure

/-! # Torsion of geometric Weyl elements -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme

universe u

/-- Over a field of characteristic zero, a geometric point of a connected reductive group that
normalizes the geometric points of a maximal torus has a positive power in those points. -/
def GeometricWeylTorsionStatement : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (H : GroupScheme (Spec (CommRingCat.of k))),
    IsConnectedReductive H →
    ∀ (T : CommGroupScheme (Spec (CommRingCat.of k))) (t : T.toGrp ⟶ H), IsMaximalTorus t →
    let U := (affinePointsTarget T.toGrp t (CommAlgCat.of k (SeparableClosure k))).range
    ∀ y : H.affinePoints (CommAlgCat.of k (SeparableClosure k)),
      U.map (MulAut.conj y).toMonoidHom = U → ∃ m : ℕ, 0 < m ∧ y ^ m ∈ U

end Langlands.Endoscopy.Weighted

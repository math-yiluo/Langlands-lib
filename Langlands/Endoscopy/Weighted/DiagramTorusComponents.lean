import Langlands.Endoscopy.Weighted.DiagramWeylMove
import Langlands.Endoscopy.Weighted.GeometricTwistCentralizer

/-! # Components of the fixed torus in a matching diagram -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme

universe u v l

/-- On geometric points the fixed center represents all components of the
fixed torus. For a strongly regular translate by a torus point, this gives
the full centralizer, and the neutral fixed torus is its torus part. -/
def DiagramTorusComponentsStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F},
    D.HasPinning →
    let A := CommAlgCat.of F (SeparableClosure F)
    ∀ {Z : DiagramCentralCocycle D} {X : Type v}
      {B : TwistedSpace (D.G.affinePoints A) X} {O : DiagramOrigin Z B}
      {ε : D.H.affinePoints A} (Q : DiagramUnramified O ε),
    let T := Q.point.twist
    let s := affinePointsTarget Q.pair.S.toGrp Q.pair.s A
    let W := (affinePointsTarget Q.torus.W.toGrp (Q.torus.w ≫ Q.pair.s) A).range
    let C := twistCenter (B.ad T.base).toMonoidHom
    s.range ⊓ B.centralizer T.base = C ⊔ W ∧
    ∀ a : affinePoints Q.pair.S.toGrp A,
      let δ := B.left (s a) T.base
      IsMulCommutative (B.centralizer δ) →
      B.centralizer δ = C ⊔ W ∧ B.centralizer δ ≤ T.I ∧
      B.centralizer δ ⊓ T.N = W ∧ IsGeometricTorusPart B δ W ∧
      ∀ {V : Type l} [MulAction (D.G.affinePoints A) V]
        (exp : V → D.G.affinePoints A) (U : Set V) (z : V),
        z ∈ U → exp z = s a → Set.InjOn exp U →
        (∀ g : D.G.affinePoints A, g • z ∈ U) →
        (∀ g : D.G.affinePoints A, exp (g • z) = g * exp z * g⁻¹) →
        MulAction.stabilizer (D.G.affinePoints A) z ⊓ T.N = W ∧
        HasAllRoots (MulAction.stabilizer (D.G.affinePoints A) z ⊓ T.N)


end Langlands.Endoscopy.Weighted

import Langlands.Endoscopy.Weighted.DiagramWeylMove

/-! # Weyl transport of regular twisted torus points -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme

universe u v

/-- In a pinned reference diagram a transporter between regular twisted
torus points acts by a fixed-group Weyl element. Such an element is
uniquely determined by its effect on the regular quotient coordinate. -/
def DiagramRegularWeylStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F},
    D.HasPinning → HasFixedRegularDirection D.t D.α →
    let A := CommAlgCat.of F (SeparableClosure F)
    let R := (affinePointsTarget D.R.toGrp D.r A).range
    let v := D.C.affinePointsTarget (D.p ≫ D.i ≫ D.incl) A
    let i := affinePointsTarget D.T.toGrp D.t A
    let q := diagramExtensionPoints D.ξ
    let W := diagramFixedWeyl R v i
    ∀ {Z : DiagramCentralCocycle D} {X : Type v}
      {B : TwistedSpace (D.G.affinePoints A) X} (O : DiagramOrigin Z B),
    i.range.comap v = R ∧
    (∀ w ∈ W, ∀ x y, q x = q y → q (w x) = q (w y)) ∧
    ∀ a, IsMulCommutative (B.centralizer (B.left (i a) O.δ)) →
      B.centralizer (B.left (i a) O.δ) ≤ i.range ∧
      (∀ g b, B.conj g (B.left (i a) O.δ) = B.left (i b) O.δ →
        ∃ w ∈ W, (∀ x, i (w x) = MulAut.conj g (i x)) ∧ q (w b) = q a) ∧
      ∀ w ∈ W, q (w a) = q a → w = 1


end Langlands.Endoscopy.Weighted

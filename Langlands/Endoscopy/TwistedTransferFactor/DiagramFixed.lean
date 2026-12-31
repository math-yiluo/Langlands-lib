import Langlands.Endoscopy.TwistedTransferFactor.GeometricTerms
import Langlands.Endoscopy.TwistedTransferFactor.DualIntertwining

/-! # The conjugation cocycle on the connected centralizer in a matching diagram -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme SimultaneousTransfer TransferFactor LocalDuality GeometricDatum
open Parameter Generic Data
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-- The Weil action on the connected centralizer is realized by lifts in the
endoscopic group acting on torus coordinates in the dual chart. -/
def GeometricDatum.Diagram.ChartAction {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {G H J : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] {α : G ≅ G} {β : H ≅ H} {φ : J ≅ J}
    {N : NormData α β} {E : Auxiliary β φ} {p : N.Pairs E} (A : Diagram N E p)
    {L : TwistedMatrixLGroup (WeilSide F)} {a : WeilSide F → ComplexGL L.n}
    {D : EndoscopicDatum L a} (C : DualChart N.chart D) : Prop :=
  ∀ w : WeilSide F, ∃ x ∈ D.group, x.2 = w⁻¹ ∧
    let u := C.g * x.1 * C.g⁻¹
    (∃ (v : DualPoints N.chart.P.torus) (b : ComplexGL L.n),
      u = C.jG v * b ∧ Commute b L.twist) ∧
    ∀ t, ∃ t', u * C.jG t * u⁻¹ = C.jG t' ∧
      ∀ y : cocharacterLattice ((CommGroupScheme.baseChange (toAlgebraicClosure F)).obj A.T),
        t' (.ofAdd (y ≫ A.j)) = t (.ofAdd (torusAction F (AlgebraicClosure F) A.T
          (weilProjection F w) y ≫ A.j))

/-- The connected centralizer maps into the fixed subgroup of the pinned torus.
On its cocharacters the central factor in the conjugation equation is the
coboundary of the inverse endoscopic coordinate. -/
def DiagramFixedStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {G H J : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] {α : G ≅ G} {β : H ≅ H} {φ : J ≅ J}
    {N : NormData α β} {E : Auxiliary β φ} {p : N.Pairs E} (A : Diagram N E p),
    A.j ≫ N.chart.a.torusIso.hom = A.j ∧
    ∀ {L : TwistedMatrixLGroup (WeilSide F)} {a : WeilSide F → ComplexGL L.n}
      {D : EndoscopicDatum L a} (C : DualChart N.chart D), A.ChartAction C → ∀ w : WeilSide F,
    ∃! c : DualPoints N.chart.P.torus, C.jG c = D.cocycle w ∧
      ∀ y : cocharacterLattice ((CommGroupScheme.baseChange (toAlgebraicClosure F)).obj A.T),
        c (.ofAdd (y ≫ A.j)) = C.s (.ofAdd (y ≫ A.j)) /
          C.s (.ofAdd (torusAction F (AlgebraicClosure F) A.T
            (weilProjection F w⁻¹) y ≫ A.j))

end Langlands.Endoscopy.TwistedTransferFactor

import Langlands.Endoscopy.Classification.LateTransferValues
import Langlands.Endoscopy.Classification.PadicStableForms

/-! # The late comparison on products of squares -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open scoped Classical ComplexOrder
open GlobalPacket
set_option autoImplicit false
set_option maxHeartbeats 1800000
universe u v w i g r o a

variable {W : Type u} [Group W] [TopologicalSpace W]
namespace PacketTable.Globalization
variable {K : Option (Quadratic W)} {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    (Γ : B.Globalization.{u,v,w,i,g,r,o,0} x)

/-- Positivity of the stable average before converting its local factors.
The outside scalar is common to the components for each tuple of tests. -/
def TransferSquares (D : B.Transfers.{u,v,w,i,g,r,o,a}) (U : Γ.AuxTransfers.{u,v,w,i,g,r,o,a})
    {R : PairFactors Γ.blocks} (h : R.Signs) : Prop :=
  letI := Fintype.ofFinite Γ.Cmp
  ∀ f, (B.group x).IsIdentitySquare f → ∀ t : Γ.Tests,
    (∀ v, (Γ.pointGroup v).IsIdentitySquare (t v)) →
    ∃ (c : ℝ) (T : Γ.Cmp → ℂ), 0 < c ∧ Γ.TransferProduct D U c f t T ∧
      0 ≤ Late.Slice.scalar (s := Γ.blocks) (k := x.G.kind) *
        ∑ z : Γ.Cmp, h.epsilon z.val * T (Late.arthur Γ.blocks x.G.kind + z)

/-- Auxiliary local relations and a comparison restricted to squares. -/
structure SquareData (D : B.Transfers.{u,v,w,i,g,r,o,a}) where
  regular : ∀ v, (Γ.jointGroup v).haar.Regular
  right : ∀ v, (Γ.jointGroup v).haar.IsMulRightInvariant
  rows : Γ.Rows
  R : PairFactors Γ.blocks
  signs : R.Signs
  aux : Γ.AuxTransfers.{u,v,w,i,g,r,o,a}
  relations : ∀ v, (aux v).PointECR1 (Γ.aux v).key ∧ (aux v).PointECR2 (Γ.aux v).key
  squares : Γ.TransferSquares D aux signs

end PacketTable.Globalization

def LocalSystem.TransferPrior (L : LocalSystem.{u,v,w,i,g,r,o,a} W) (G : Index (Quadratic W)) : Prop :=
  ∀ ψ, L.GlobalCase G ψ →
    ∃ Γ : (L.table G.extension).Globalization.{u,v,w,i,g,r,o,0} (G.key ψ),
      Nonempty (Γ.SquareData (L.transfer G.extension))

/-- Derive Fourier positivity and unitarity without a separate matching
hypothesis at the Arthur representative or comparison on arbitrary tests. -/
def TransferSquaresStatement : Prop :=
  (∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K} (Γ : B.Globalization.{u,v,w,i,g,r,o,0} x)
    {D : B.Transfers.{u,v,w,i,g,r,o,a}} (S : Γ.SquareData D),
    let Z := Γ.transferFactors S.R S.signs 1 one_pos
    0 < x.G.degree → D.PointECR1 x → D.PointECR2 x →
    (Γ.fibre (D := D.row) (Γ.packetSlice Z)).SquareExtracted ∧ B.OccurrenceForms x) ∧
  ∀ {W : Type u} [Group W] [TopologicalSpace W] (L : LocalSystem.{u,v,w,i,g,r,o,a} W)
    (C : Comparisons W) (G : Index (Quadratic W)),
    let A := L.row.componentClaims (L.row.squareComparisons.{u,v,w,i,g,r,o,a,o,g} C)
    (∀ ψ, L.PointCharacter G ψ) → L.TransferPrior G → A.unitarityInput G ∧
      ((∀ ψ, ¬ L.GlobalCase G ψ → (L.table G.extension).UnitaryMembers (G.key ψ)) →
        A.UnitaryStage G ∧ ∀ ψ, (L.table G.extension).OccurrenceForms (G.key ψ))

end Langlands.Endoscopy.Classification

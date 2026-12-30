import Langlands.Endoscopy.Classification.OutsideFactors

/-! # Square comparison with fixed tests at the remaining places -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open GlobalPacket
open scoped Classical ComplexOrder
set_option autoImplicit false
set_option maxHeartbeats 3000000
universe u v w i g r o a

namespace PacketTable.Globalization
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K} (Γ : B.Globalization.{u,v,w,i,g,r,o,0} x)

/-- Values from the fixed outside test, indexed after the Arthur shift,
are multiplied into the terms before forming the stable average. -/
def withOutside (O T : Γ.Cmp → ℂ) (z : Γ.Cmp) : ℂ :=
  O (Late.arthur Γ.blocks x.G.kind + z) * T z

/-- For each tuple of variable squares the local transfer products may
also carry a common positive scalar. The outside function stays fixed. -/
def OutsideSquares (D : B.Transfers.{u,v,w,i,g,r,o,a}) (U : Γ.AuxTransfers.{u,v,w,i,g,r,o,a})
    {R : PairFactors Γ.blocks} (h : R.Signs) (O : Γ.Cmp → ℂ) : Prop :=
  letI := Fintype.ofFinite Γ.Cmp
  ∀ f, (B.group x).IsIdentitySquare f → ∀ t : Γ.Tests,
    (∀ v, (Γ.pointGroup v).IsIdentitySquare (t v)) →
    ∃ (c : ℝ) (T : Γ.Cmp → ℂ), 0 < c ∧ Γ.TransferProduct D U c f t T ∧
      0 ≤ Late.Slice.scalar (s := Γ.blocks) (k := x.G.kind) *
        ∑ z : Γ.Cmp, h.epsilon z.val * Γ.withOutside O T (Late.arthur Γ.blocks x.G.kind + z)

end PacketTable.Globalization

/-- Nonvanishing at the shifted origin suffices. Recover the usual Fourier
distributions without retaining any of the outside factors in them. -/
def OutsideSquaresStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K} (Γ : B.Globalization.{u,v,w,i,g,r,o,0} x)
    (R : PairFactors Γ.blocks) (h : R.Signs) (D : B.Transfers.{u,v,w,i,g,r,o,a})
    [(B.group x).haar.Regular] [(B.group x).haar.IsMulRightInvariant],
    let Z := Γ.transferFactors R h 1 one_pos
    let F := Γ.fibre (D := D.row) (Γ.packetSlice Z)
    0 < x.G.degree → (B.UnitaryMembers x → F.SquareExtracted) ∧
    ∀ [∀ v, (Γ.pointGroup v).haar.Regular] [∀ v, (Γ.pointGroup v).haar.IsMulRightInvariant],
      Γ.Rows → D.PointECR1 x → D.PointECR2 x → ∀ U : Γ.AuxTransfers.{u,v,w,i,g,r,o,a},
      (∀ v, (U v).PointECR1 (Γ.aux v).key ∧ (U v).PointECR2 (Γ.aux v).key) →
      ∀ O : Γ.Cmp → ℂ, O 0 ≠ 0 → Γ.OutsideSquares D U h O →
        (Nonempty (B.packet x).Occ → 0 < O 0) ∧ F.SquareExtracted ∧ B.OccurrenceForms x

end Langlands.Endoscopy.Classification

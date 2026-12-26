import Langlands.Endoscopy.TwistedTransferFactor.DualChart

/-! # The twisted coordinate under conjugation by the endoscopic extension -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme SimultaneousTransfer Parameter Generic Data

universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- The matrix identity of KS (4.2.1) in the aligned torus. The central factor
and the twisted torus coboundary vanish on the fixed coroot lattice. -/
def DualIntertwiningStatement : Prop :=
  ∀ {K : Type u} [Field K] {G H : GroupScheme (Spec (CommRingCat.of K))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] {α : G ≅ G} {θ : H ≅ H}
    {N : NormChart α θ} {W : Type v} [Group W] [TopologicalSpace W]
    {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n} {D : EndoscopicDatum L a}
    (C : DualChart N D),
    (∀ z ∈ center L.toMatrixLGroup, ∃! c : DualPoints N.P.torus,
      C.jG c = z ∧ ∀ y ∈ N.P.rootDatum.corootSpan ℤ, c (.ofAdd y) = 1) ∧
    ∀ x ∈ D.group, let u := C.g * x.1 * C.g⁻¹
    ∀ (v : DualPoints N.P.torus) (b : ComplexGL L.n), u = C.jG v * b → Commute b L.twist →
    ∃ c : DualPoints N.P.torus, C.jG c = D.cocycle x.2 ∧
      u * C.jG C.s * u⁻¹ = C.jG (C.s * pullDual N.a.torusIso.hom v / v / c) ∧
      ∀ t, u * C.jG C.s * u⁻¹ = C.jG t → ∀ y ∈ N.P.rootDatum.corootSpan ℤ,
        y ≫ N.a.torusIso.hom = y → t (.ofAdd y) = C.s (.ofAdd y)

end Langlands.Endoscopy.TwistedTransferFactor

import Langlands.Endoscopy.TwistedTransferFactor.AuxiliaryComparison

/-! # The dual twist difference on the pullback -/

noncomputable section
namespace Langlands.Endoscopy.TwistedTransferFactor

open Parameter Generic Data ZPair
universe u v w y
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

/-- On the dual of the pullback, the difference uses only the original torus coordinate. -/
def DualPullback.IsDifference {W : Type u} {T : Type v} {B : Type w} {C : Type y}
    [Group W] [CommGroup T] [CommGroup B] [CommGroup C] [MulDistribMulAction W B]
    [MulDistribMulAction W C] (P : DualPullback W T B C) (θ : MulAut C)
    (δ : P.quotient.Q →* C) : Prop := ∀ x y, δ (P.quotient.proj (x,y)) = y / θ y

local notation "T[" Y "]" => (Multiplicative Y →* ℂˣ)

/-- In the original torus coordinates the twisted element is the product of `s`
with a representative of the twist commuting with the section. -/
def DualSection.Adapted {W Y : Type u} [Group W] [TopologicalSpace W] [AddCommGroup Y]
    {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n} {D : EndoscopicDatum L a}
    {i : T[Y] →* D.group} {α : W →* MulAut T[Y]} {C : Type u} [CommGroup C]
    [TopologicalSpace C] [MulDistribMulAction W C]
    (V : DualSection α (target L.toMatrixLGroup) ((Subgroup.inclusion D.le).comp i) C)
    (θ : MulAut C) (s : C) : Prop :=
  ∃ τ : ComplexGL L.n × W, (D.s, 1) = (V.R.k s).val * τ ∧
    (∀ y, τ * (V.R.k y).val = (V.R.k (θ y)).val * τ) ∧
    ∀ w, τ * (V.g w).val = (V.g w).val * τ

/-- The twist fixes the small torus, commutes with the Weil action, and gives a
continuous equivariant difference map on the quotient. -/
def TwistDescentStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
    {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n} (D : EndoscopicDatum L a)
    {Y : Type u} [AddCommGroup Y] {i : T[Y] →* D.group} {α : W →* MulAut T[Y]}
    {C : Type u} [CommGroup C] [TopologicalSpace C] [IsTopologicalGroup C]
    [MulDistribMulAction W C]
    (V : DualSection α (target L.toMatrixLGroup) ((Subgroup.inclusion D.le).comp i) C)
    (θ : MulAut C) (s : C), V.Adapted θ s →
    Continuous θ ∧ (∀ t, θ (V.R.ι t) = V.R.ι t) ∧ (∀ (w : W) y, θ (w • y) = w • θ y) ∧
    ∀ {B : Type u} [CommGroup B] [TopologicalSpace B] [MulDistribMulAction W B]
      (P : DualPullback W T[Y] B C), P.j = V.R.ι →
      (∃! δ, P.IsDifference θ δ) ∧ ∀ δ, P.IsDifference θ δ →
        Continuous δ ∧ ∀ w x, δ (P.quotient.action w x) = w • δ x

end Langlands.Endoscopy.TwistedTransferFactor

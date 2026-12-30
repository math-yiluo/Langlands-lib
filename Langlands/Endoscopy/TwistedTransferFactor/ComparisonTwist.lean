import Langlands.Endoscopy.TwistedTransferFactor.TwistDescent

/-! # The twist of the dual comparison cocycle -/

noncomputable section
namespace Langlands.Endoscopy.TwistedTransferFactor

open Parameter Generic Data ZPair Intermediary
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

local notation "T[" Y "]" => (Multiplicative Y →* ℂˣ)

/-- Torus coordinates of a matrix cochain. -/
def DualSection.InTorus {W Y : Type u} [Group W] [TopologicalSpace W] [AddCommGroup Y]
    {L : MatrixLGroup W} {i : T[Y] →* L.group} {α : W →* MulAut T[Y]}
    {C : Type u} [CommGroup C] [TopologicalSpace C] [MulDistribMulAction W C]
    (V : DualSection α (target L) i C) (c : W → ComplexGL L.n) (z : W → C) : Prop :=
  ∀ w, (V.R.k (z w)).val = (c w, 1)

/-- The conjugation cocycle in the original torus and the twist difference of the
original lift ratio and of the descended comparison. -/
def ComparisonTwistStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
    {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n} (D : EndoscopicDatum L a)
    {Y : Type u} [AddCommGroup Y] {i : T[Y] →* D.group} {α : W →* MulAut T[Y]}
    {C : Type u} [CommGroup C] [TopologicalSpace C] [MulDistribMulAction W C]
    (V : DualSection α (target L.toMatrixLGroup) ((Subgroup.inclusion D.le).comp i) C),
    (∃! z, V.InTorus D.cocycle z) ∧ ∀ z, V.InTorus D.cocycle z →
    Continuous z ∧ (∀ w v, z (w * v) = z w * w • z v) ∧
    ∀ (θ : MulAut C) s, V.Adapted θ s →
    let U := subgroup (source D) i α
    let p := proj (source D) i α
    ∀ r, V.R.LiftRatio p V.g ((Subgroup.inclusion D.le).comp U.subtype) r →
    (∀ x, r x / θ (r x) = s / (p x • s) / z (p x)) ∧
    (Realizable (source D) i α →
      ∀ {B : Type u} [CommGroup B] [MulDistribMulAction W B] (P : DualPullback W T[Y] B C),
      P.j = V.R.ι → ∀ δ, P.IsDifference θ δ → ∀ l b, P.IsParameter p l r b →
        ∀ w, δ (b w) = s / (w • s) / z w)

end Langlands.Endoscopy.TwistedTransferFactor

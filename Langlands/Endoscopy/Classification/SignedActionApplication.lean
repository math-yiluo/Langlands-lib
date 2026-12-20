import Langlands.Endoscopy.Classification.LeviSignedTrace

/-! # From normalized GL descents to a finite action on actual sections -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open Packet Whittaker
open scoped Classical
universe u v w i g r o a
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}

namespace GeneralLinear
variable (L : B.GeneralLinear) (p : B.Presentation x)

/-- The Whittaker-normalized operator on a standard module and its irreducible quotient. -/
structure StandardSource (b : B.C.Block) (θ : MulAut (L.points b)) where
  V : Type r
  [add : AddCommGroup V]
  [module : Module ℂ V]
  I : Representation ℂ (L.points b) V
  N : Subgroup (L.points b)
  χ : N →* ℂˣ
  Ω : functionals N χ I
  twist : WhittakerTwist θ I Ω
  square : Function.Involutive twist.op
  q : I.IntertwiningMap (L.factor b).representation
  projection : TwistedGL.IsStandardProjection q

attribute [instance] StandardSource.add StandardSource.module

abbrev Sources (θ : ∀ b, MulAut (L.points b)) :=
  ∀ b, (∃ j, p.gl j = b) → L.StandardSource b (θ b)

/-- The involutions on the actual GL models are normalized by descent. -/
def Descends (θ : ∀ b, MulAut (L.points b)) (S : L.Sources p θ) (U : L.Twists p) : Prop :=
  U.θ = θ ∧ ∀ b hb, TwistedGL.IsArthurDescent (L.factor b).representation (S b hb).twist (U.T b)

end GeneralLinear

namespace Transfers.Operators
variable {D : Transfers.{u,v,w,i,g,r,o,a} B} (R : D.Operators) (p : B.Presentation x)
    (c : p.Class) (A : p.Normalizer →* Module.End ℂ (R.Space p c))

/-- Change the representative on the left by `l`. The output of the unpaired
map receives the inverse factor through the Weyl translate. -/
def RebasedValues : Prop :=
  ∀ (n : p.Normalizer) (l : R.linear.Levi p) (f : R.Space p c) g,
    (A n f).1.1 g = R.linear.inducing p c l
      (R.extension p n.2 (Multiplicative.toAdd n.1) c
        (R.translate p n.2 c l⁻¹ ((R.normalized p n.2 c f).1.1 g)))

/-- The two factors and their composite on the residual generator, in Levi coordinates. -/
def ResidualValues : Prop :=
  ∀ k, (B.packet p.residual).toSupport k = c →
  ∀ (b : (B.P p.residual).family.Full) (ε : (B.group p.residual).X),
    (∀ (f : R.Space p c) g, R.translate p 1 c (1, ε)⁻¹ ((R.normalized p 1 c f).1.1 g) =
      R.linear.inducing p c (1, ε)⁻¹ (f.1.1 g)) ∧
    (∀ v, R.linear.inducing p c (1, ε) (R.extension p 1 b c v) =
      (B.packet p.residual).pairing k b • R.linear.inducing p c (1, ε) v) ∧
    ∀ f, A (p.residualGen (Multiplicative.ofAdd b)) f = (B.packet p.residual).pairing k b • f

/-- The action on each inducing class and the finite-order input for one presentation. -/
def SignedActionApplicationStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : Transfers.{u,v,w,i,g,r,o,a} B}
    (R : D.Operators) {x : Key K} (p : B.Presentation x)
    (θ : ∀ b, MulAut (R.linear.points b)) (S : R.linear.Sources p θ),
    ∃ U : R.linear.Twists p, R.linear.Descends p θ S U ∧
    ∀ F : R.LeviFactors p, R.SignedLifts p U → (∀ j, Function.Involutive (θ (p.gl j))) →
    D.ECR2 p.residual → (∀ w s, F.ProductIdentity U w s) →
    (B.packet p.residual).ConstantOnFibers →
    (∀ c, R.NormalizedUnit p c) → (∀ c, ∃ T : R.Translates p c, T.Natural ∧ T.Composes) →
    (∀ c, ∃ A : p.Normalizer →* Module.End ℂ (R.Space p c),
      (∀ z, (R.selfMap p z c).toLinearMap = A (p.word z)) ∧
      R.RebasedValues p c A ∧ R.ResidualValues p c A ∧
      (∀ w, Function.Bijective (R.normalized p w c)) ∧
      ∀ z, Function.Bijective (R.selfMap p z c)) ∧
    ∀ (z : p.Word) (c : p.Class), ∃ n : ℕ, 0 < n ∧ (R.selfMap p z c).toLinearMap ^ n = 1

end Transfers.Operators
end Langlands.Endoscopy.Classification.PacketTable

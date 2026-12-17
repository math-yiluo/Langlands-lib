import Langlands.Ngo.CameralFrameTransfer
import Langlands.Ngo.CameralRegularEvaluation

/-! # Transfer of the group schemes represented by cameral families -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
universe u v w z t

namespace Langlands.Ngo
namespace Cameral

variable {k : Type u} [Field k] {I : Type v} [Finite I] {J : Type w} [Finite J]
  {X : Type u} {Y : Type z} [AddCommGroup X] [AddCommGroup Y]
  {G : RootDatum I X Y} {H : RootDatum J X Y} {h : IsRootSubdatum G H}
  {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)}
  {D E C : Type t} [Group D] [Group E] [Group C]
  {ρ : EtaleRightTorsor S D} {σ : EtaleRightTorsor S E} {Q : EtaleRightTorsor S C}
  {a : D →* G.Aut} {b : E →* H.Aut} {θ : C →* D} {φ : C →* E}
  {A : ToralTwist f ρ a} {B : ToralTwist f σ b}
  {δ : Q.ChangeOfGroup ρ θ} {η : Q.ChangeOfGroup σ φ}
  {ν : B.base.bundle ⟶ A.base.bundle} (l : IsFramedTransfer h A B δ η ν)
  {M : GroupScheme A.base.bundle.left} {N : GroupScheme B.base.bundle.left}
  (e : Evaluation A M) (e' : Evaluation B N)

/-- Equality of torus values in every common frame over every test. -/
def MatchesTransfer (m : (baseChange ν.left).obj M ⟶ N) : Prop :=
  ∀ {T : Over S} (c : T ⟶ B.base.bundle) (p : Frame B η c)
    (y : Over.mk c.left ⟶ ((baseChange ν.left).obj M).X),
      e'.eval p.outer (y ≫ m.hom.hom) =
        e.eval (p.transfer l rfl).outer (baseChangePointsEquiv ν.left M (Over.mk c.left) y)

/-- Transfer is characterized by evaluation everywhere. It becomes invertible
on any base where the ambient parameter is regular semisimple. -/
def HasTransfer : Prop :=
  ∃ m : (baseChange ν.left).obj M ⟶ N, MatchesTransfer l e e' m ∧
    (∀ n, MatchesTransfer l e e' n → n = m) ∧
    ∀ {Y : Scheme.{u}} (c : Y ⟶ B.base.bundle.left), (c ≫ ν.left) ⁻¹ᵁ A.regular = ⊤ →
      IsIso ((baseChange c).map m)

end Cameral

/-- Transfer in the twisted fixed and root models, for a common torsor
inducing compatible actions on the split Cartan and torus. -/
def CameralTwistedTransferStatement : Prop :=
  ∀ (k : Type u) [Field k] {I : Type v} [Finite I] {J : Type w} [Finite J]
    {X : Type u} {Y : Type z} [AddCommGroup X] [AddCommGroup Y]
    [Module.Free ℤ X] [Module.Finite ℤ X] [Module.Free ℤ Y] [Module.Finite ℤ Y]
    {G : RootDatum I X Y} {H : RootDatum J X Y} [G.IsReduced] [H.IsReduced]
    (h : IsRootSubdatum G H) (g₀ : G.Base) (h₀ : H.Base),
    GoodCharacteristic k g₀ → GoodCharacteristic k h₀ →
    ∀ {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)}
      {D E C : Type t} [Group D] [Group E] [Group C]
      {ρ : EtaleRightTorsor S D} {σ : EtaleRightTorsor S E} {Q : EtaleRightTorsor S C}
      {a : D →* G.Aut} {b : E →* H.Aut} {θ : C →* D} {φ : C →* E}
      {A : ToralTwist f ρ a} {B : ToralTwist f σ b}
      {δ : Q.ChangeOfGroup ρ θ} {η : Q.ChangeOfGroup σ φ}
      {ν : B.base.bundle ⟶ A.base.bundle} (l : Cameral.IsFramedTransfer h A B δ η ν)
      {M : GroupScheme A.base.bundle.left} {N : GroupScheme B.base.bundle.left}
      (e : Cameral.Evaluation A M) (e' : Cameral.Evaluation B N),
        (e.IsFixed ∧ e'.IsFixed) ∨ (e.IsRoot ∧ e'.IsRoot) → Cameral.HasTransfer l e e'

end Langlands.Ngo

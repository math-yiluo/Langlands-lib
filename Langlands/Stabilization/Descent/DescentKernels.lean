import Langlands.Stabilization.Coefficient.Global
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # The centre diagram for a regular auxiliary sum -/

noncomputable section

namespace Langlands.Stabilization.Descent

open Coefficient Endoscopy.Data Endoscopy.Parameter

/-- Fixed centres in the smallest local endoscopic Levi of MW VI.6.10.
`Z` is the centre at the common upper Levi. The two vertical local maps
from the twisted relative centres are `first` and `second`. -/
structure LocalCentreDiagram where
  H : Type
  [groupH : CommGroup H]
  M : Subgroup H
  R : Subgroup H
  L : Subgroup H
  Z : Subgroup H
  r_le : R ≤ M
  z_le : Z ≤ R ⊓ L
  X : Type
  Y : Type
  [groupX : CommGroup X]
  [groupY : CommGroup Y]
  first : X →* M ⧸ R.subgroupOf M
  second : Y →* H ⧸ L

attribute [instance] LocalCentreDiagram.groupH LocalCentreDiagram.groupX LocalCentreDiagram.groupY

namespace LocalCentreDiagram

/-- The map $\hat\iota_v$ of VI.6.10 (13) sends a class to its two projections. -/
def branch (c : LocalCentreDiagram) :
    (c.M ⧸ c.Z.subgroupOf c.M) →* (c.M ⧸ c.R.subgroupOf c.M) × (c.H ⧸ c.L) :=
  (QuotientGroup.map (c.Z.subgroupOf c.M) (c.R.subgroupOf c.M) (MonoidHom.id _)
    fun _ hx => (c.z_le hx).1).prod
    (QuotientGroup.map (c.Z.subgroupOf c.M) c.L c.M.subtype fun _ hx => (c.z_le hx).2)

/-- The product of the two local inverse kernel orders. -/
def weight (c : LocalCentreDiagram) : ℚ :=
  (Nat.card c.first.ker : ℚ)⁻¹ * (Nat.card c.second.ker : ℚ)⁻¹

end LocalCentreDiagram

variable {W : Type*} [Group W] [TopologicalSpace W] {A B : TwistedMatrixLGroup W}
  {a : W → ComplexGL A.n} {b : W → ComplexGL B.n}

/-- A common realization of the two global endoscopic centres, with their
intersections with the original fixed centres, and the localizations. -/
structure CentreDiagram (D : EndoscopicDatum A a) (E : EndoscopicDatum B b) (V : Type*) where
  H : Type
  [groupH : CommGroup H]
  ambient : fixedH D →* H
  inj : Function.Injective ambient
  levi : fixedH E ≃* H
  place : V → LocalCentreDiagram
  loc : ∀ v, H →* (place v).M
  compatible : ((fixedG A).subgroupOf (fixedH D)).map ambient ≤
    ((fixedG B).subgroupOf (fixedH E)).map levi.toMonoidHom
  trivial : ∀ v, ambient.range ≤
    ((place v).Z.subgroupOf (place v).M).comap (loc v)

attribute [instance] CentreDiagram.groupH

namespace CentreDiagram

variable {D : EndoscopicDatum A a} {E : EndoscopicDatum B b} {V : Type*}
  (c : CentreDiagram D E V)

/-- The embedded fixed centre of the ambient endoscopic group. -/
def G' : Subgroup c.H := c.ambient.range

/-- Its intersection with the original fixed centre, in the common model. -/
def G : Subgroup c.H := ((fixedG A).subgroupOf (fixedH D)).map c.ambient

/-- The corresponding intersection for the Levi. -/
def M : Subgroup c.H := ((fixedG B).subgroupOf (fixedH E)).map c.levi.toMonoidHom

/-- Left vertical arrow on relative centres. -/
def vertical : (c.M ⧸ c.G.subgroupOf c.M) →* c.H ⧸ c.G' :=
  QuotientGroup.map _ _ c.M.subtype fun _ hx => Subgroup.map_le_range _ _ hx

/-- First stage of the lower path, before projecting to both local quotients. -/
def diagonal : (c.H ⧸ c.G') →* ∀ v, (c.place v).M ⧸ (c.place v).Z.subgroupOf (c.place v).M :=
  MonoidHom.pi fun v => QuotientGroup.map _ _ (c.loc v) (c.trivial v)

/-- Pullback of the family of upper Levi centres to the global Levi centre. -/
def common : Subgroup c.H :=
  ⨅ v, ((c.place v).Z.subgroupOf (c.place v).M).comap (c.loc v)

/-- The two factorizations of the comparison map in VI.6.10 (12). -/
def Commutes (d : (c.M ⧸ c.G.subgroupOf c.M) →* ∀ v, (c.place v).X × (c.place v).Y) : Prop :=
  ∀ x v, ((c.place v).first (d x v).1, (c.place v).second (d x v).2) =
    (c.place v).branch (c.diagonal (c.vertical x) v)

end CentreDiagram

/-- The local kernel calculation and the product of the inverse kernel orders
in MW VI.6.10 (12)–(13) for an elliptic extension. -/
def DescentKernelsStatement : Prop :=
  ∀ {W : Type*} [Group W] [TopologicalSpace W] {A B : TwistedMatrixLGroup W}
    {a : W → ComplexGL A.n} {b : W → ComplexGL B.n}
    {D : EndoscopicDatum A a} {E : EndoscopicDatum B b} {V : Type*} [Fintype V]
    (c : CentreDiagram D E V)
    (d : (c.M ⧸ c.G.subgroupOf c.M) →* ∀ v, (c.place v).X × (c.place v).Y),
    D.IsElliptic → barredCentreOrder E ≠ 0 → Function.Surjective c.vertical →
    Function.Surjective c.diagonal → Function.Surjective d → c.Commutes d →
    (∀ v, Nat.card (c.place v).branch.ker =
      (c.place v).Z.relIndex ((c.place v).R ⊓ (c.place v).L)) ∧
    (Nat.card c.vertical.ker : ℚ)⁻¹ = iLevi D E ∧
    Nat.card c.diagonal.ker = c.G'.relIndex c.common ∧
    (Nat.card d.ker : ℚ)⁻¹ * ∏ v, (c.place v).weight =
      iLevi D E * (c.G'.relIndex c.common : ℚ)⁻¹ *
        ∏ v, ((c.place v).Z.relIndex ((c.place v).R ⊓ (c.place v).L) : ℚ)⁻¹

end Langlands.Stabilization.Descent

import Langlands.Endoscopy.Classification.OrderedDescent
import Langlands.Endoscopy.SimultaneousTransfer.LeviBifactor

/-! # Restriction of rational classes for ordered induction -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet HarmonicAnalysis MeasureTheory SimultaneousTransfer PrincipalCuts
universe u v w i g r o a b

namespace LocalGroup
attribute [local instance high] TwistedSpace.quotientMeasurableSpace LocalGroup.conjugation

/-- A change of representative preserving the quotient measure, orbit map
and discriminant multiplier. -/
def SameOrbit {G : LocalGroup.{g}} (A B : Orbit G 1) : Prop :=
  letI := A.second
  let T := TwistedSpace.ofAut (1 : MulAut G.X)
  A.discriminant = B.discriminant ∧
    ∃ e : QuotientIntegration.LeftQuotient (T.centralizer A.point) ≃ᵐ
        QuotientIntegration.LeftQuotient (T.centralizer B.point),
      MeasurePreserving e A.measure.ν B.measure.ν ∧
      ∀ h k : G.X, e (Quotient.mk _ h) = Quotient.mk _ k → T.conj h A.point = T.conj k B.point

/-- Coefficient of a discriminant-normalized orbital value. -/
def Measured.coeff {L G : LocalGroup.{g}} {ι : G.X → L.X} {R : L.ConjugacyRow}
    (A : Measured G ι R) (j : Fin R.count) : ℂ :=
  (R.term j).weight / ((A.orbit j).discriminant : ℂ)

abbrev Measured.Index {L G : LocalGroup.{g}} {ι : G.X → L.X} {R : L.ConjugacyRow}
    (_A : Measured G ι R) := Fin R.count

/-- Compare two sets of relative factors and fix their common scalar at
one pair of representatives if the source list is nonempty. -/
def RestrictionFactors (F : Type b) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {I J : Type} (l : I → ℂ) (g : J → ℂ)
    (e : I ≃ J) (c : ℂˣ) : Prop :=
  ∃ (b : Bifactor F I) (B : Bifactor F J) (δ : I → ℂˣ) (Δ : J → ℂˣ),
    (∀ i, l i = δ i) ∧ (∀ j, g j = Δ j) ∧ b.IsFactor δ ∧ B.IsFactor Δ ∧
    (∀ i, Bifactor.RootRestriction (b.roots i) (B.roots (e i))) ∧
    (∀ i j, Bifactor.PairingRestriction (b.cycles i j) (B.cycles (e i) (e j))) ∧
    (Nonempty I → ∃ i, δ i = c * Δ (e i))

end LocalGroup

namespace PacketTable.Transfers
open LocalGroup
attribute [local instance high] LocalGroup.conjugation

/-- Restriction on the common regular locus. The target bijection concerns
the joint classes of the two ordered factors. -/
def OrderedCuts.Restriction {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {s : A (B.P x).I} (Y : OrderedCuts D x s)
    (F : Type b) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] : Prop :=
  ∃ (S : ∀ δ, Ambient (B.acting x s) (Y.groupOrbits.source δ))
    (P : ∀ δ, Ambient (B.acting (D.choice x s).pos.key 0) (Y.groupOrbits.pos δ))
    (N : ∀ δ, Ambient (B.acting (D.choice x s).neg.key 0) (Y.groupOrbits.neg δ)),
    ∀ p z (γ : (Y.leviOrbits p z).Regular),
    ∃ (A : OnLevi (Y.ambient.cut p) ((Y.leviOrbits p z).source γ))
      (U : OnLevi (Y.pos.cut (Y.rows.target p z).1) ((Y.leviOrbits p z).pos γ))
      (V : OnLevi (Y.neg.cut (Y.rows.target p z).2) ((Y.leviOrbits p z).neg γ))
      (E : Extension A) (H : Extension U) (J : Extension V)
      (δ : Y.groupOrbits.Regular) (c : ℂˣ)
      (e : A.Index ≃ (S δ).Index)
      (t : U.Index × V.Index ≃ (P δ).Index × (N δ).Index),
      (∀ j, SameOrbit (E.lift j) ((S δ).orbit (e j))) ∧
      RestrictionFactors F A.coeff (S δ).coeff e c ∧
      ∀ j, SameOrbit (H.lift j.1) ((P δ).orbit (t j).1) ∧
        SameOrbit (J.lift j.2) ((N δ).orbit (t j).2) ∧
        U.coeff j.1 * V.coeff j.2 = (c : ℂ) * ((P δ).coeff (t j).1 * (N δ).coeff (t j).2)

/-- Restriction of rational classes implies the measured constant-term criterion. -/
def OrderedRestrictionStatement : Prop :=
  Bifactor.LeviBifactorStatement.{b,0,0} →
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {s : A (B.P x).I} (Y : OrderedCuts D x s)
    (F : Type b) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F],
    Y.Restriction F → Y.MeasuredDescent

end PacketTable.Transfers
end Langlands.Endoscopy.Classification

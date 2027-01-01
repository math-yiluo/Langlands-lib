import Langlands.Endoscopy.Classification.AubertMeasuredLevis
import Langlands.Endoscopy.Classification.AubertMeasuredRows
import Langlands.Endoscopy.Classification.OrderedRestriction
import Langlands.Endoscopy.SimultaneousTransfer.AdjointPower

/-! # Normalized coefficients of an ordered orbital equation -/

noncomputable section
open CategoryTheory
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Classification.PacketTable.Orbital.Datum
open Langlands.GroupScheme SimultaneousTransfer LocalGroup
open scoped PointInstances
attribute [local instance high] LocalGroup.conjugation
universe b g
variable {F : Type b} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (m : Datum F)

/-- The factor with twist constant and without the moving discriminants. -/
def reduced (x : m.N.Pairs m.E) : ℂˣ := m.scalar * m.terms.prime x

/-- Coordinates on one equation, keeping occurrences of rational classes. -/
structure Fibre (I : Type) where
  pair : I → m.N.Pairs m.E
  scale : ℂˣ

/-- Read a measured source list and a joint target list in these coordinates. -/
def Fibre.Reads {m : Datum F} {I J : Type} (d : m.Fibre I) (s : I → ℂ) (t : J → ℂ) : Prop :=
  (∀ i, s i = ((d.scale * m.reduced (d.pair i) : ℂˣ) : ℂ)) ∧ ∀ j, t j = (d.scale : ℂ)

variable [CharZero F] {L P N : LocalGroup.{g}} {O : OrderedOrbits L P N}
  {c : m.S.CentralMeasures} {r : m.S.TorusMeasures} (C : O.Classes (m.localMatching c r))
  (δ : m.N.rows m.E)

/-- A rational lift of the row determines both its scale and the matching
pair for each source index, including its proof of membership in the locus. -/
def fibre : m.Fibre (Fin (O.source (C.row δ)).count) where
  pair i := ⟨(δ.val,(C.source δ i).val.val),(m.reps δ).classes.mem (C.source δ i)⟩
  scale := C.scale δ / Units.mk0 _ (m.E.discriminant_ne_zero δ.val)

/-- The source orbit and the ordered product carry their actual moving
discriminants in the rational coordinates of the equation. -/
def Discriminants {G U V : LocalGroup.{g}} {inc : G.X → L.X} {π : U.X → P.X} {ν : V.X → N.X}
    (S : Measured G inc (O.source (C.row δ))) (A : Measured U π (O.pos (C.row δ)))
    (B : Measured V ν (O.neg (C.row δ))) : Prop :=
  (∀ i, ((S.orbit i).discriminant : ℂ) = sqrtDiscriminant m.X.α (C.source δ i).val.val) ∧
  ∀ j k, ((A.orbit j).discriminant : ℂ) * (B.orbit k).discriminant =
    sqrtDiscriminant (Iso.refl m.H) (m.E.project δ.val.val)

/-- Divide the two raw equations by the measured discriminants. The same
unit multiplies the reduced source factor and every ordered target pair. -/
def OrderedCoefficientsStatement : Prop :=
  ∀ {F : Type b} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (m : Datum F),
    m.A.relative.IsFactor m.reduced ∧
    (∀ (a : ℂˣ) x, (m.adjust a).reduced x = a * m.reduced x) ∧
    ∀ {L P N : LocalGroup.{g}} {O : OrderedOrbits L P N}
      {c : m.S.CentralMeasures} {r : m.S.TorusMeasures} (C : O.Classes (m.localMatching c r))
      {h : rationalPoints m.X.G → L.X} {k : rationalPoints m.H → P.X × N.X},
    C.SourceOrbits h → C.ProductTarget k →
    ∀ (δ : m.N.rows m.E) {G U V : LocalGroup.{g}} {inc : G.X → L.X} {π : U.X → P.X} {ν : V.X → N.X}
      (S : Measured G inc (O.source (C.row δ))) (A : Measured U π (O.pos (C.row δ)))
      (B : Measured V ν (O.neg (C.row δ))),
    m.Discriminants C δ S A B → (m.fibre C δ).Reads S.coeff
      (fun j : A.Index × B.Index => A.coeff j.1 * B.coeff j.2)

end Langlands.Endoscopy.Classification.PacketTable.Orbital.Datum

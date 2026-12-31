import Langlands.Endoscopy.Classification.AubertRowScale
import Langlands.Endoscopy.Classification.PacketMatchingProof

/-! # Ordered matching in the row normalization of a measured atlas -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Langlands.Endoscopy.Classification.PacketTable
open Langlands.GroupScheme HarmonicAnalysis SimultaneousTransfer PrincipalCuts Packet
open scoped PointInstances
universe u v w i g r o a b

variable {F : Type b} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]

namespace Orbital
namespace Datum
variable (m : Datum F) (c : ℂˣ)

/-- Keep the representatives and relative factors while changing the scalar. -/
def adjust : Datum F where
  X := m.X
  H := m.H
  E := m.E
  S := m.S
  conv := m.conv
  ordinary := m.ordinary
  trivial := m.trivial
  N := m.N
  A := m.principalData.scaledFactors c
  measures := m.measures
  reps := m.reps
  terms := m.terms
  scalar := c * m.scalar
  normalized z := by
    change m.N.twistRoot * ((c : ℂ) * (m.A.Δ z : ℂ)) = ((c : ℂ) * m.scalar) * _
    rw [mul_left_comm, m.normalized z, mul_assoc]

theorem adjust_iff (f : m.SourceTest) (t : m.TargetTest) :
    (m.adjust c).Equations f t ↔ m.Equations f ((c : ℂ)⁻¹ • t) :=
  (((m.principalData.scaled c).matches_iff m.reps f t).symm).trans
    (m.principalData.matches_scaled c f t)

end Datum

theorem Ordered.matches_scaled {L P M : LocalGroup.{g}} (C : Ordered F L P M)
    (c : ℂˣ) (f : SchwartzBruhat L.X) (p : SchwartzBruhat P.X) (n : SchwartzBruhat M.X) :
    C.Matches f ((c : ℂ)⁻¹ • (fun z : P.X × M.X => p z.1 * n z.2)) ↔
      Transfer.Matches (C.m.adjust c).A (C.source f)
        (Rational.test C.m.ordinary (C.target p n)) := by
  refine Iff.trans ?_ ((C.m.adjust_iff c (C.source f) (C.target p n)).symm.trans
    (((C.m.adjust c).equations_iff _ _).trans ((C.m.adjust c).raw_iff _ _)))
  constructor
  · rintro ⟨h,hval,hrows⟩
    have eq : h = (c : ℂ)⁻¹ • C.target p n := Subtype.ext (funext hval)
    exact eq ▸ hrows
  · exact fun h => ⟨_,fun _ => rfl,h⟩

end Orbital
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}

/-- The ordered factor is divided by the change of tensor coordinates. -/
def orderedUnit (B : PacketTable.{u,v,w,i,g,r,o} K) (G H J : B.C.G) : ℂˣ :=
  (B.correctionUnit G / (B.correctionUnit H * B.correctionUnit J))⁻¹

theorem orderedUnit_inv (G H J : B.C.G) :
    (B.orderedUnit G H J : ℂ)⁻¹ = B.tensorRatio G H J := by
  simp only [orderedUnit, Units.val_inv_eq_inv_val, inv_inv, Units.val_div_eq_div_val,
    Units.val_mul, correctionUnit, Units.val_mk0, tensorRatio]

namespace Orbital.Atlas
variable (U : Atlas F D) (x : Key K) (s : A (B.P x).I)

def orderedIndex (D : B.Transfers.{u,v,w,i,g,r,o,a}) (x : Key K) (s : A (B.P x).I) :
    OrderedIndex D :=
  let c := D.choice x s
  ⟨(B.P x).group,c.pos.factor.param.group,c.neg.factor.param.group,c.xi⟩

variable {x s} (C : Ordered F (B.group x) (B.Y.group (D.choice x s).pos.factor.param.group)
  (B.Y.group (D.choice x s).neg.factor.param.group))

abbrev rowDatum (x : Key K) (s : A (B.P x).I)
    (C : Ordered F (B.group x) (B.Y.group (D.choice x s).pos.factor.param.group)
      (B.Y.group (D.choice x s).neg.factor.param.group)) : Datum F :=
  C.m.adjust (B.orderedUnit (B.P x).group (D.choice x s).pos.factor.param.group
    (D.choice x s).neg.factor.param.group)

def target (t : (U.table.row.E x s).Tests) : (C.m.S.tests C.m.conv).Test :=
  Rational.test C.m.ordinary (C.target t.1.val t.2.val)

theorem row_embedding (look : U.ordered (orderedIndex D x s) = some C)
    (f : B.S.Test (B.P x).group) (t : (U.table.row.E x s).Tests) :
    (U.table.row.E x s).Matches f t ↔
      Transfer.Matches (rowDatum (D := D) x s C).A (C.source f) (U.target C t) := by
  let j := orderedIndex D x s
  change U.ordRelation (orderedIndex D x s) f (B.tensorRatio j.G j.H j.J • B.S.tensor t.1 t.2) ↔ _
  unfold ordRelation
  rw [look, ← orderedUnit_inv]
  exact C.matches_scaled _ f t.1.val t.2.val

/-- Supply the matching equivalence on the row table from the ordered entry
of the atlas. The two test conditions concern quotient measures and integrands. -/
def groupChart (look : U.ordered (orderedIndex D x s) = some C)
    (Y : U.table.row.OrderedCuts x s)
    (central : C.m.S.CentralMeasures) (tori : C.m.S.TorusMeasures)
    (R : Y.groupOrbits.Classes ((rowDatum (D := D) x s C).localMatching central tori))
    (hS : ∀ f, B.S.Support (B.P x) s f → R.SourceTest f (C.source f))
    (hT : ∀ t : (U.table.row.E x s).Tests,
      R.TargetTest (Transfers.OrderedCuts.pair (D := U.table.row) (x := x) (s := s) t)
        (U.target C t)) :
    Y.GroupChart ((rowDatum (D := D) x s C).localMatching central tori) where
  classes := R
  source := C.source
  target := U.target C
  onSource := hS
  onTarget := hT
  embedding f _ t := U.row_embedding C look f t

end Orbital.Atlas
end Langlands.Endoscopy.Classification.PacketTable

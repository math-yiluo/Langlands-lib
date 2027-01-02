import Langlands.Endoscopy.Classification.OrderedPowers
import Langlands.Endoscopy.Classification.OrderedClassTransport

/-! # Two ordered descent criteria on a single family of measured charts -/

noncomputable section
open CategoryTheory
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Classification.PacketTable.Orbital
open Langlands.GroupScheme SimultaneousTransfer PrincipalCuts LocalGroup Packet Filter HarmonicAnalysis
open scoped PointInstances
attribute [local instance high] LocalGroup.conjugation
set_option maxHeartbeats 1200000
universe u v w i g r o a z
namespace Atlas.MeasuredRows.Incidence

/-- Restrict on the common locus and use the full Levi rows at central powers.
The ambient presentations and the calibrated data are fixed for both. -/
def OrderedJointStatement : Prop :=
  ∀ {F : Type g} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {s : Packet.A (B.P x).I} {A : Atlas F D} {Y : A.table.row.OrderedCuts x s}
    (M : A.MeasuredRows Y)
    (L : ∀ p t, LeviRows.{g,g,z} F (Y.leviOrbits p t)) (I : ∀ p, M.Lines (L p))
    (S : ∀ p, M.Incidence (L p) (I p)) (_H : ∀ p, Coordinates M (L p) (I p))
    (X : ∀ δ, Ambient (B.acting x s) (Y.groupOrbits.source δ))
    (U : ∀ δ, Ambient (B.acting (A.table.row.choice x s).pos.key 0) (Y.groupOrbits.pos δ))
    (V : ∀ δ, Ambient (B.acting (A.table.row.choice x s).neg.key 0) (Y.groupOrbits.neg δ))
    (T : ∀ p, Y.Presentations p),
    let P := fun p => { T p with source := X, pos := U, neg := V }
    let O := fun p t => (L p t).common M.datum (I p t).target
    let Z := ({ Y with leviOrbits := O } : A.table.row.OrderedCuts x s)
    (∀ p t, ∀ row0 : (O p t).Regular,
      let R := L p t
      let d := R.lower M.datum (I p t).target row0
      let r := R.classes.row d
      let f := R.upper M.datum (I p t).target row0
      let δ := M.classes.row f
      let J := (P p).levi t r
      let Q := (P p).positive t r
      let N := (P p).negative t r
      R.entry.m.Discriminants R.classes d J Q N ∧ M.datum.Discriminants M.classes f (X δ) (U δ) (V δ) ∧
      ∃ (b : R.Transport M.datum M.classes (I p t).source (I p t).target row0)
        (E : Extension J) (G : Extension Q) (K : Extension N),
        (∀ j, SameOrbit (E.lift j) ((X δ).orbit (b.source j))) ∧
        ∀ j, SameOrbit (G.lift j.1) ((U δ).orbit (b.target j).1) ∧
          SameOrbit (K.lift j.2) ((V δ).orbit (b.target j).2)) →
    (∀ p, (S p).MeasuredAt (P p)) → (∀ p, (S p).Geometry (P p)) →
    Z.Restriction F ∧ (∀ p, Y.ClassDescent p F) ∧ Z.MeasuredDescent ∧ ∀ p, Y.WeightDescent p

end Atlas.MeasuredRows.Incidence
end Langlands.Endoscopy.Classification.PacketTable.Orbital

import Langlands.Endoscopy.Classification.OrderedPinning
import Langlands.Endoscopy.Classification.OrderedCommon

/-! # Restriction at a measured common ordered row -/
noncomputable section
open CategoryTheory
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Classification.PacketTable.Orbital
open Langlands.GroupScheme SimultaneousTransfer LocalGroup
open scoped PointInstances
attribute [local instance high] LocalGroup.conjugation
universe g z

/-- The chart is constructed with the single calibration of a pinned
provisional datum. The relation is an index of the construction. -/
inductive Datum.Based {F : Type g} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (m : Datum F) :
    (n : Datum F) → (n.N.Pairs n.E → m.N.Pairs m.E → Prop) → Prop where
  | align (n : Datum F) (R : n.N.Pairs n.E → m.N.Pairs m.E → Prop) (H : m.Pinned n R) :
      Based m (n.adjust (m.calibration n R)) R

/-- Both weight comparisons for a single common parameter, retaining the
original lists, presentations and permutations. -/
def OrderedRowComparisonStatement : Prop :=
  ∀ {F : Type g} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {I P N G J K : LocalGroup.{g}}
    {O : OrderedOrbits I P N} {T : OrderedOrbits G J K}
    (L : LeviRows.{g,g,z} F O) (m : Datum F)
    {central : m.S.CentralMeasures} {tori : m.S.TorusMeasures}
    (C : T.Classes (m.localMatching central tori))
    {h : rationalPoints m.X.G → G.X} {k : rationalPoints m.H → J.X × K.X},
    C.SourceOrbits h → C.ProductTarget k →
    ∀ (D : LeviCoordinates m.X.α L.entry.m.X.α) (W : AuxiliaryLevi m.E L.entry.m.E),
    m.Based L.entry.m (m.Along L.entry.m D W.up) →
    ∀ p : W.commonRows m.N L.entry.m.N,
      let gamma := L.lower m W p
      let delta := L.upper m W p
      ∀ {I' P' N' G' J' K' : LocalGroup.{g}}
        {i : I'.X → I.X} {j : P'.X → P.X} {l : N'.X → N.X}
        {s : G'.X → G.X} {t : J'.X → J.X} {v : K'.X → K.X}
        (A : Measured I' i ((L.common m W).source p)) (U : Measured P' j ((L.common m W).pos p))
        (V : Measured N' l ((L.common m W).neg p)) (S : Measured G' s (T.source (C.row delta)))
        (B : Measured J' t (T.pos (C.row delta))) (E : Measured K' v (T.neg (C.row delta))),
        L.entry.m.Discriminants L.classes gamma A U V → m.Discriminants C delta S B E →
        ∀ (e : A.Index ≃ S.Index) (q : U.Index × V.Index ≃ B.Index × E.Index),
        (∀ a, ∃ g, (rationalTwist m.X.α).conj g
          (D.chart.j (L.classes.source gamma a).val.val) = (C.source delta (e a)).val.val) →
        let c := (L.entry.m.fibre L.classes gamma).scale / (m.fibre C delta).scale
        RestrictionFactors F A.coeff S.coeff e c ∧
          ∀ y : U.Index × V.Index, U.coeff y.1 * V.coeff y.2 = (c : ℂ) * (B.coeff (q y).1 * E.coeff (q y).2)

end Langlands.Endoscopy.Classification.PacketTable.Orbital

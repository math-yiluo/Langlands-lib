import Langlands.Endoscopy.Classification.OrderedRowComparison
import Langlands.Endoscopy.Classification.OrderedIncidence

/-! # One coefficient family on the geometric support for ordered powers -/
noncomputable section
open CategoryTheory
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Classification.PacketTable.Orbital
open Langlands.GroupScheme SimultaneousTransfer PrincipalCuts LocalGroup Packet Filter HarmonicAnalysis
open scoped PointInstances
attribute [local instance high] LocalGroup.conjugation
universe u v w i g r o a z
variable {F : Type g} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]

namespace Datum

/-- One step in the Levi matching locus, with a common split parameter.
The root and pairing coordinates only concern a single translation. -/
structure Step (l : Datum F) (z : rationalPoints l.X.G) (w : rationalPoints l.H) where
  parameter : CentralParameter F
  scalar : Fˣ
  move : ∀ x : l.N.Pairs l.E, ∃ y : l.N.Pairs l.E,
    y.val.1.val = w * x.val.1.val ∧ y.val.2 = z * x.val.2 ∧
    parameter.Compares scalar l.A.relative x y

/-- Use the chosen lift without identifying different parameters with the same row. -/
def atRow (m : Datum F) {A P N : LocalGroup.{g}} {O : OrderedOrbits A P N}
    {c : m.S.CentralMeasures} {r : m.S.TorusMeasures}
    (C : O.Classes (m.localMatching c r)) (d : m.N.rows m.E) {δ : O.Regular}
    (h : C.row d = δ) : m.Fibre (Fin (O.source δ).count) :=
  h ▸ m.fibre C d

end Datum

namespace Atlas.MeasuredRows.Incidence
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {s : Packet.A (B.P x).I} {A : Atlas F D} {Y : A.table.row.OrderedCuts x s}
    {M : A.MeasuredRows Y} {p : Y.P}
    {L : ∀ t, LeviRows.{g,g,z} F (Y.leviOrbits p t)} {I : M.Lines L}
    (S : M.Incidence L I) (P : Y.Presentations p)

/-- Absolute normalization on the full graph and cocharacter data on the
full Levi, both fixed before selecting any active sublists. -/
structure Coordinates (M : A.MeasuredRows Y) {p : Y.P}
    (L : ∀ t, LeviRows.{g,g,z} F (Y.leviOrbits p t)) (I : M.Lines L) where
  based : ∀ t, M.datum.Based (L t).entry.m
    (M.datum.Along (L t).entry.m (I t).source (I t).target.up)
  step : ∀ t, (L t).entry.m.Step (I t).z (I t).w

def Coordinates.character (H : Coordinates M L I) (t : Y.rows.Weyl p) : ℂˣ :=
  (H.step t).parameter.value (H.step t).scalar

/-- Unit on a supported occurrence. The ambient lift is independent of the
Weyl occurrence, power and member of the support. -/
def ratio (t : Y.rows.Weyl p) (n : ℕ) (δ : Y.groupOrbits.Regular) (j : S.Target t n δ) : ℂˣ :=
  (M.datum.fibre M.classes (M.lift δ)).scale /
    ((L t).entry.m.fibre (L t).classes (S.lower t n δ j)).scale

abbrev weights := S.coefficients S.ratio

/-- Discriminants at the actual lifts on the two sides. -/
def MeasuredAt : Prop :=
  (∀ δ,
        let d := M.lift δ
        let y := M.classes.row d
        M.datum.Discriminants M.classes d (P.source y) (P.pos y) (P.neg y)) ∧
  ∀ t n δ (j : S.Target t n δ),
    let d := S.lower t n δ j
    let y := (L t).classes.row d
    (L t).entry.m.Discriminants (L t).classes d (P.levi t y) (P.positive t y) (P.negative t y)

/-- Active source bijection with the measured relation and rational
conjugacy at the two chosen lifts. -/
def SourceMap (n : ℕ) (δ : Y.groupOrbits.Regular) (q : (Y.ambient.cut p).Slice) : Prop :=
  let X := q.group (P.source δ)
  let U := fun t : S.Source n δ => q.levi (P.levi t.1 t.2.val)
  ∃ e : (Σ t, (U t).Active) ≃ X.Active, ∀ t (j : (U t).Active),
    q.related (P.source δ) (P.levi t.1 t.2.val) (e ⟨t,j⟩).val j.val ∧
    (I t.1).Related n
      (((L t.1).entry.m.atRow (L t.1).classes (S.lower t.1 n δ t.2) (S.row t.1 n δ t.2)).pair j.val)
      ((M.datum.atRow M.classes (M.lift δ) (M.lift_row δ)).pair (e ⟨t,j⟩).val)

/-- The two active target factors are partitioned together, with the Weyl
label fixed. -/
def TargetMap (t : Y.rows.Weyl p) (n : ℕ) (δ : Y.groupOrbits.Regular)
    (q : (Y.pos.cut (Y.rows.target p t).1).Slice) (v : (Y.neg.cut (Y.rows.target p t).2).Slice) : Prop :=
  let X := (q.group (P.pos δ)).prod (v.group (P.neg δ))
  let U := fun j : S.Target t n δ => (q.levi (P.positive t j.val)).prod (v.levi (P.negative t j.val))
  ∃ e : (Σ j, (U j).Active) ≃ X.Active, ∀ j (k : (U j).Active),
    q.related (P.pos δ) (P.positive t j.val) (e ⟨j,k⟩).val.1 k.val.1 ∧
    v.related (P.neg δ) (P.negative t j.val) (e ⟨j,k⟩).val.2 k.val.2

/-- Unweighted slice comparisons with fixed levels and shifts. -/
def Geometry : Prop :=
  let C := Y.ambient.cut p
  let Q := fun t => Y.pos.cut (Y.rows.target p t).1
  let N := fun t => Y.neg.cut (Y.rows.target p t).2
  ∃ (b : Subgroup.center C.M) (d : ∀ t, Subgroup.center (Q t).M)
    (e : ∀ t, Subgroup.center (N t).M),
    b.val ∈ C.leviGroup.identity ∧
    (∀ f, Y.Supported p f → ∃ T : C.Level b f,
      IsCompact {m : C.M | m.val ∈ T.K} ∧ (∀ u ∈ T.K, u.val ∈ (B.group x).identity) ∧
      ∀ m, f m ≠ 0 → ∀ᶠ n in atTop, C.StrictCoset T.K (b.val ^ n) m ∧
        ∀ δ, S.SourceMap P n δ ⟨T.K,b.val ^ n,m⟩) ∧
    (∀ t (f : SchwartzBruhat (Q t).M) (h : SchwartzBruhat (N t).M),
      ∃ (T : (Q t).Level (d t) f) (U : (N t).Level (e t) h),
        IsCompact {m : (Q t).M | m.val ∈ T.K} ∧ IsCompact {m : (N t).M | m.val ∈ U.K} ∧
        ∀ m l, f m ≠ 0 → h l ≠ 0 → ∀ᶠ n in atTop,
          (Q t).StrictCoset T.K ((d t).val ^ n) m ∧ (N t).StrictCoset U.K ((e t).val ^ n) l ∧
          ∀ δ, S.TargetMap P t n δ ⟨T.K,(d t).val ^ n,m⟩ ⟨U.K,(e t).val ^ n,l⟩)

/-- Both partitions at the specified slices and the resulting class descent. -/
def OrderedPowersStatement : Prop :=
  ∀ {F : Type g} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {s : Packet.A (B.P x).I} {A : Atlas F D} {Y : A.table.row.OrderedCuts x s}
    {M : A.MeasuredRows Y} {p : Y.P}
    {L : ∀ t, LeviRows.{g,g,z} F (Y.leviOrbits p t)} {I : M.Lines L}
    (S : M.Incidence L I) (P : Y.Presentations p) (H : Coordinates M L I),
    S.MeasuredAt P →
    (∀ t n δ, (S.weights t n δ).support = S.support t n δ) ∧
    (∀ n δ q, S.SourceMap P n δ q →
      q.SourcePartition (T := Σ t, ↥(S.weights t n δ).support)
        (fun j => (H.character j.1 : ℂ)^n * S.weights j.1 n δ j.2.val) (P.source δ)
        (fun j => P.levi j.1 j.2.val) F) ∧
    (∀ t n δ q v, S.TargetMap P t n δ q v →
      q.TargetPartition (T := ↥(S.weights t n δ).support) (fun j => S.weights t n δ j.val)
        (P.pos δ) (fun j => P.positive t j.val) v (P.neg δ) (fun j => P.negative t j.val)) ∧
    (S.Geometry P → Y.ClassDescent p F)

end Atlas.MeasuredRows.Incidence
end Langlands.Endoscopy.Classification.PacketTable.Orbital

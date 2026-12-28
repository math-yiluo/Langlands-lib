import Langlands.Endoscopy.CoTempered.OrderedCutModels

/-! # Common product charts for the bounded packet table -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Tempered PacketTable.Transfers
open SimultaneousTransfer LocalGroup.OrderedOrbits OrderedCutModels OrderedResidual
universe t v k i g r o a z

namespace OrderedRowCharts

variable {F : Type g} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {W : Type t} [Group W] [TopologicalSpace W]
    {K : Option (Quadratic W)} {B : PacketTable.{t,v,k,i,g,max (g+1) r,o} K}
    {D : B.Transfers.{t,v,k,i,g,max (g+1) r,o,a}} {x : Key K} {s : A (B.P x).I}

/-- The ordered parabolic cuts and the rational matching chart of one row. -/
structure View (F : Type g) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (D : B.Transfers.{t,v,k,i,g,max (g+1) r,o,a})
    (x : Key K) (s : A (B.P x).I) where
  Y : D.OrderedCuts x s
  X : SourceSpace F
  V : StableSpace F
  m : LocalMatching X V
  chart : ProductChart Y m
  solutions : Nonempty (LocalMatching.LocalSolutions.{g,z} m)
  grid : Y.GridSpan

/-- One chart per representative, including the tempered original of
each co-tempered row. Proofs of membership in the range do not index
different choices. -/
abbrev Rows (F : Type g) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (D : B.Transfers.{t,v,k,i,g,max (g+1) r,o,a})
    (n : ℕ) :=
  ∀ x : Key K, x.G.degree ≤ n → x.G.CoTempered x.ψ ∨ x.G.Tempered x.ψ →
    ∀ s, View.{t,v,k,i,g,r,o,a,z} F D x s

/-- Geometry at the co-tempered row and equality of weighted triples
with the tempered chart whenever the group and embedding data agree. -/
structure Descent {n : ℕ} (T : B.Operators.{t,v,k,i,g,r,o,g} F)
    (R : Rows.{t,v,k,i,g,r,o,a,z} F D n) (x : Key K) (hx : x.G.degree ≤ n)
    (co : x.G.CoTempered x.ψ) (s : A (B.P x).I) (d : B.Swap x) : Prop where
  ambient : Standard T x s (R x hx (.inl co) s).Y.ambient
  pos : Standard T (D.choice x s).pos.key 0 (R x hx (.inl co) s).Y.pos
  neg : Standard T (D.choice x s).neg.key 0 (R x hx (.inl co) s).Y.neg
  relabel : Nonempty ((R x hx (.inl co) s).Y.rows.Relabel (D.packetRows x s))
  kinds : D.InnerKinds x s
  levi : (R x hx (.inl co) s).Y.LeviCharts.{t,v,k,i,g,max (g+1) r,o,a,g,z} F
  radicals : (R x hx (.inl co) s).Y.OuterRadicals
  measured : (R x hx (.inl co) s).Y.MeasuredDescent
  lifts : ∀ p, ∃ L : (R x hx (.inl co) s).Y.TestLifts p, L.Orbital ∧ L.CompactAverages
  common : ∀ t : A (B.P d.original).I,
    (B.P x).family.det s = (B.P d.original).family.det t →
    (D.choice d.original t).pos.key.G = (D.choice x s).pos.key.G →
    (D.choice d.original t).neg.key.G = (D.choice x s).neg.key.G →
    (D.choice d.original t).pos.factor.eta = (D.choice x s).pos.factor.eta →
    (D.choice d.original t).neg.factor.eta = (D.choice x s).neg.factor.eta →
    HEq (triples (R x hx (.inl co) s).Y.groupOrbits)
      (triples (R d.original hx (.inr d.tempered) t).Y.groupOrbits)

structure Lemmas : Prop where
  cuts : OrderedCutModelsStatement.{t,v,k,i,g,r,o,a,z}
  criteria : OrderedCriteria.{t,v,k,i,g,max (g+1) r,o,a}
  signs : OrderedPacketSignsStatement.{t,v,k,i,g,max (g+1) r,o,a}
  connected : Classification.OrderedConnectedStatement.{t,v,k,i,g,r,o}
  orbital : OrderedOrbitalStatement.{g,g}
  transfer : Transfer.MatchingStatement.{g}
  matching : PacketTable.Transfers.OrderedMatchingStatement.{t,v,k,i,g,max (g+1) r,o,a,g,z}
  chart : OrderedChartStatement.{t,v,k,i,g,max (g+1) r,o,a,g,z}

end OrderedRowCharts

open OrderedRowCharts

set_option maxHeartbeats 3000000 in
/-- Restriction of product matching to packet tensors and its use at
the two ends of a swap with a common system of cuts. -/
def OrderedRowChartsStatement : Prop :=
  ∀ {F : Type g} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {W : Type t} [Group W] [TopologicalSpace W]
    {K : Option (Quadratic W)} {B : PacketTable.{t,v,k,i,g,max (g+1) r,o} K}
    {D : B.Transfers.{t,v,k,i,g,max (g+1) r,o,a}} {x : Key K} {s : A (B.P x).I},
    (∀ (Y : D.OrderedCuts x s) {X : SourceSpace F} {V : StableSpace F}
        {m : LocalMatching X V} (C : ProductChart Y m),
      ∃ P : Y.GroupChart m, P.classes = C.classes ∧ P.source = C.source) ∧
    (OrderedRowCharts.Lemmas.{t,v,k,i,g,r,o,a,z} → ∀ [CharZero F] {n : ℕ}
      (T : B.Operators.{t,v,k,i,g,r,o,g} F) (R : Rows.{t,v,k,i,g,r,o,a,z} F D n)
      (hx : x.G.degree ≤ n) (co : x.G.CoTempered x.ψ) (d : B.Swap x),
      (∀ y, B.Presents y) →
      (∀ e : K = none, Nonempty (e ▸ B : PacketTable (W := W) none).OrdinaryCatalog) →
      Descent T R x hx co s d →
      let Y := (R x hx (.inl co) s).Y
      Y.Inputs T.models ∧ Y.OriginalRows d)

end Langlands.Endoscopy.CoTempered

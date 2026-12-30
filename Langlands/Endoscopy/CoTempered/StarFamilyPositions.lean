import Langlands.Endoscopy.CoTempered.StarSegmentPair
import Langlands.Endoscopy.CoTempered.StarFamilyLevi

/-! # Family comparisons in segment coordinates -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet PacketCoordinates
open ECR StarPrincipalRow Aubert.General GeneralLinear AubertLevi MixedProductTensor
open StarPairColumn StarHeadPacket StarHeadPair TableJacquetData StarLinearSegment
open PadicField.TopologicalData
open scoped Classical
universe t v k i g r o a w u

namespace StarFamilyPositions

/-- The tested representation is the tensor of the last singleton with a
head of the remaining segment, in ordinary block coordinates. -/
def LastTensor {p₀ : ℕ} [Fact p₀.Prime] {F : PadicField.{u} p₀} {T : F.TopologicalData}
    (Δ : Segment.{r,u} T) {m n : ℕ} :
    letI := T.topology
    SmoothRep.{0,u,max u r} ℂ (GeneralLinear m F.Carrier) →
    ∀ (_U M : Subgroup (GeneralLinear n F.Carrier)), Rep.{max u r} ℂ M → Prop :=
  letI := T.topology
  fun P U M W => ∃ (h : 1 < Δ.length) (l : ℕ)
    (Y : SmoothRep.{0,u,max u r} ℂ (GeneralLinear l F.Carrier))
    (f : M →* GeneralLinear m F.Carrier × GeneralLinear l F.Carrier),
    Realizes T (Δ.initial (Δ.length-1) (by omega)) Y ∧
    (∃ d e j, LastChart Δ d (Δ.length-1) (Nat.sub_pos_of_lt h)
      (Nat.sub_lt (Nat.zero_lt_of_lt h) Nat.one_pos) e j U M f) ∧
    W = Rep.of ((external P.representation Y.representation).comp f)

/-- The two comparisons with presentations only involve a single GL head
at a time. At the split plane the packet condition uses the table's own
factor, independently of the choice of interior head. -/
def Presentations {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g u r,o} K} {W : Type w} [DecidableEq W]
    {U : PacketTable.Transfers.{t,v,k,i,g,max g u r,o,a} B} (O : U.Operators)
    {p₀ : ℕ} [Fact p₀.Prime] {F : PadicField.{u} p₀} (T : F.TopologicalData) :
    letI := T.topology
    ∀ (_D : TableJacquetData B F.Carrier W), TableLabels B W → ℕ → TableOcc B → W → ℕ →
    (W → ∀ n, SmoothRep.{0,u,max g u r} ℂ (GeneralLinear n F.Carrier) → Prop) → Prop :=
  letI := T.topology
  fun D M N σ ρ d attached =>
    (∀ (h : 0 < D.rank ρ) (A : SupercuspidalRep.{u,max g u r} (F := F.Carrier) (n := D.rank ρ)),
      attached ρ (D.rank ρ) A.obj →
      let b := line T h A
      (∀ hd : 0 < d,
        let Δ := centered b d hd
        ∀ S : SmoothRep.{0,u,max g u r} ℂ (GeneralLinear (D.rank ρ * d) F.Carrier),
        Realizes T Δ S → ∀ j, M.label σ.key j = (ρ,d) →
        let c := (B.P σ.key).block j
        InitialPairRows.Charts.{t,v,k,i,g,max u r,o,a,w,u} D O S c ∧
        ∀ x s : TableOcc B, InFamily σ s.key → InitialPairKeys.Pair c x s →
          (s.param M).count (ρ,d) = 2 → ∀ p : B.Presentation s.key,
          p.residual = x.key → p.t = 1 → (∀ i, p.gl i = c) →
            letI := T.generalLinearLocallyCompactSpace (D.rank ρ * d)
            letI := T.generalLinearNonarchimedean (D.rank ρ * d)
            ∃ H', ∃ P : TableLevi B F.Carrier s.code.1 H' (D.rank ρ),
              D.levi s.code.1 (D.rank ρ) H' = some P ∧
              P.HeadCoordinates (D.seg ρ d) (O.model p) (O.linear.product p) S
                (LastTensor Δ (n := D.rank ρ * d) (D.seg ρ d))) ∧
      ∀ (hd : 0 < d-2) (Q : SmoothRep.{0,u,max g u r} ℂ (GeneralLinear (D.rank ρ * (d-2)) F.Carrier)),
        Realizes T (centered b (d-2) hd) Q → ∀ y : Key K, InFamily σ y →
        y.G.Tempered y.ψ → (B.P y).bad = 0 → ∀ j, M.label y j = (ρ,d-2) →
          InitialPairRows.Charts.{t,v,k,i,g,max u r,o,a,w,u} D O Q ((B.P y).block j)) ∧
    ∀ x y : TableOcc B, InFamily σ x.key → y.key.G.degree ≤ N →
      x.key.G = Index.splitEven 0 → y.key.G = Index.splitEven 1 →
      y.param M = Multiset.replicate 2 (ρ,1) → D.rank ρ = 1 → d = 3 →
      StarFamilyHeads.AtPlane.{t,v,k,i,g,max u r,o,w,u} D M (D.seg ρ 1) ρ x

end StarFamilyPositions

/-- Assemble the four rows and the required presentation and plane comparisons
from a common attachment and the indicated coordinates. -/
def StarFamilyPositionsStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g u r,o} K} {W : Type w} [DecidableEq W]
    {U : PacketTable.Transfers.{t,v,k,i,g,max g u r,o,a} B} (O : U.Operators)
    {p₀ : ℕ} [Fact p₀.Prime] {F : PadicField.{u} p₀} (T : F.TopologicalData),
    letI := T.topology
    ∀ (D : TableJacquetData B F.Carrier W) (M : TableLabels B W) (N : ℕ) (σ : TableOcc B)
      (ρ : W) (d : ℕ) (attached : W → ∀ n, SmoothRep.{0,u,max g u r} ℂ (GeneralLinear n F.Carrier) → Prop)
      (c : F.Carrier ≃+* F.Carrier) (hc : Continuous c) (hc' : Continuous c.symm),
    let a := dualAction (D.rank ρ) c hc hc'
    2 ≤ d → D.AttachedRank attached → D.SegAttached T.toLocalFieldData attached →
    (∀ X, attached ρ (D.rank ρ) X → attached ρ (D.rank ρ) (SmoothRep.pullback a X)) →
    FiniteInduction.{t,v,k,i,g,max u r,o,w,u} D ρ d → D.SupportGeometry ρ a →
    (∀ l, 0 < l → d-2 ≤ l → l ≤ d →
      StarSegmentRows.Positions.{t,v,k,i,g,max u r,o,w,u} T D ρ l a) →
    StarFamilyPositions.Presentations.{t,v,k,i,g,r,o,a,w,u} O T D M N σ ρ d attached →
    StarFamilyLevi.Models.{t,v,k,i,g,max u r,o,a,w,u} O T D M N σ ρ d

end Langlands.Endoscopy.CoTempered

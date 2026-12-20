import Langlands.Endoscopy.ECR.CenteredPacket
import Langlands.Representation.Classification.SpehPairEqualCenter
import Langlands.Representation.Classification.TadicBlockCombinatorics

/-! # Shortening the tempered blocks of a GL parameter -/

noncomputable section
namespace Langlands.Endoscopy.ECR.SymmetricBlocks
open GeneralLinear PadicField.TopologicalData EndpointProduct OrdinarySelection
open Langlands.Classification Langlands.Classification.SegmentCenter
open scoped Classical
universe v w
variable {p : ℕ} [Fact p.Prime] {E : PadicField.{v} p}

/-- The unitary cuspidal label and positive length of a block `ρ ⊠ S_l`. -/
structure TemperedBlock (T : E.TopologicalData) where
  ρ : T.CuspidalDatum.{w,v}
  unitary : ρ.IsUnitary
  l : ℕ
  pos : 0 < l

namespace TemperedBlock
variable {T : E.TopologicalData} (b : TemperedBlock.{v,w} T)

/-- The centered GL segment attached to the block. -/
def segment : T.Segment.{w,v} := tadicCenteredSegment b.ρ b.l b.pos 0

theorem segment_injective : Function.Injective (segment.{v,w} (T := T)) := by
  rintro ⟨ρ, hρ, l, hl⟩ ⟨τ, hτ, n, hn⟩ h
  obtain ⟨rfl,rfl,_⟩ := (TadicBlockCombinatorics.tadicCenteredSegment_eq_iff hτ hρ).mp h
  rfl

theorem center : HasCenter b.segment 0 := SpehPair.hasCenter_tadicCenteredSegment b.unitary _ _ _

theorem common (a : Multiset (TemperedBlock.{v,w} T)) : CommonCenter (a.map segment) 0 := by
  intro Δ hΔ
  obtain ⟨c,_,rfl⟩ := Multiset.mem_map.mp hΔ
  exact c.center

/-- The replacement `ρ ⊠ S_{l-2}`, with the zero-dimensional term omitted. -/
def shorter (_h : 1 < b.l) : Multiset (TemperedBlock.{v,w} T) :=
  if h : 2 < b.l then {⟨b.ρ,b.unitary,b.l-2,by omega⟩} else 0

/-- Replace the full multiplicity of a block, retaining every other summand. -/
def shorten (h : 1 < b.l) (a : Multiset (TemperedBlock.{v,w} T)) : Multiset (TemperedBlock.{v,w} T) :=
  a.filter (· ≠ b) + a.count b • b.shorter h

theorem map_shorter (h : 1 < b.l) :
    (b.shorter h).map segment = interiorOf b.segment h := by
  unfold shorter interiorOf
  split_ifs with h₁ h₂
  · rw [Multiset.map_singleton]
    congr 1
    change 1 < b.segment.length at h
    simp only [segment, dropBase, Segment.member, Segment.dropLastNonempty,
      tadicCenteredSegment, CuspidalDatum.twist_twist, Nat.cast_one]
    rw [Nat.cast_sub (by omega : 2 ≤ b.l), Nat.cast_ofNat,
      show 0 - ((b.l : ℝ) - 2 - 1) / 2 = 1 + (0 - ((b.l : ℝ) - 1) / 2) by ring]
    rfl
  · have := (show ¬1 < b.l - 1 from ‹¬1 < (b.segment.dropLastNonempty h).length›)
    omega
  · have := (show 1 < b.l - 1 from ‹1 < (b.segment.dropLastNonempty h).length›)
    omega
  · simp

theorem count (a : Multiset (TemperedBlock.{v,w} T)) :
    (a.map segment).count b.segment = a.count b :=
  Multiset.count_map_eq_count' segment a segment_injective b

theorem map_shorten (h : 1 < b.l) (a : Multiset (TemperedBlock.{v,w} T)) :
    (b.shorten h a).map segment = trimCopies (a.map segment) b.segment h := by
  unfold shorten trimCopies
  rw [Multiset.map_add, Multiset.map_nsmul, b.map_shorter, b.count,
    Multiset.filter_map]
  congr 2
  apply Multiset.filter_congr
  intro c _
  exact (not_congr segment_injective.eq_iff).symm

variable {m n : ℕ} [TopologicalSpace E.Carrier] [ValuativeRel E.Carrier]
    [IsNonarchimedeanLocalField E.Carrier] [ValuativeExtension (Padic p) E.Carrier]
    [IsModuleTopology (Padic p) E.Carrier]
local notation "𝒟" => ({} : E.TopologicalData)

theorem trimming (b : TemperedBlock.{v,max v w} 𝒟) (h : 1 < b.l)
    (a : Multiset (TemperedBlock.{v,max v w} 𝒟))
    {V : Simple.{v,max v w} (GeneralLinear n E.Carrier)}
    {Y : Simple.{v,max v w} (GeneralLinear m E.Carrier)}
    (hV : Multisegment.IsLanglandsHead (a.map segment) V.obj)
    (hY : Multisegment.IsLanglandsHead ((b.shorten h a).map segment) Y.obj) :
    CenteredTrimming b.segment (a.count b) V Y := by
  refine ⟨b.center,h,_,common a,b.count a,hV,?_⟩
  rwa [← b.map_shorten h]

end TemperedBlock
end Langlands.Endoscopy.ECR.SymmetricBlocks

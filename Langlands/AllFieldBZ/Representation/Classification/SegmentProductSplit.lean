import Langlands.AllFieldBZ.Representation.Classification.SegmentCuspidalContent
import Langlands.AllFieldBZ.Representation.Derivative.OrderedCuspidalProductNondegeneracyProof

/-! Splitting an actual normalized segment product into its first block and tail. -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory

namespace Langlands.AllFieldBZ.Classification.SegmentProductSplit

open LocalFieldPackage.TopologicalData Langlands.AllFieldBZ.Derivative

universe uF uV

variable {F : LocalFieldPackage.{uF}} {T : F.TopologicalData}

/-- The ordered segment and block data after the first entry. -/
def tail {n k : ℕ} (d : SegmentProductDatum.{uV,uF} T n) (h : d.length = k + 2) :
    SegmentProductDatum.{uV,uF} T (d.shape.tailRank h) where
  length := k + 1
  segments j := d.segments (d.shape.tailIndex h j)
  degree_sum := rfl
  blocks j := d.blocks (d.shape.tailIndex h j)

theorem tail_hasSegmentSocles {n k : ℕ} (d : SegmentProductDatum.{uV,uF} T n)
    (h : d.length = k + 2) (hd : d.HasSegmentSocles) : (tail d h).HasSegmentSocles :=
  fun _ => hd _

/-- The head-tail product isomorphism specialized to segment data. -/
theorem nonempty_iso_binary {n k : ℕ} (d : SegmentProductDatum.{uV,uF} T n)
    (h : d.length = k + 2) :
    letI := T.topology
    Nonempty (d.induced ≅ (generalLinearRankCast T (d.shape.headRank_add_tailRank h)).obj
      ((T.binaryNormalizedProductFunctor (d.shape.headRank h) (d.shape.tailRank h)).obj
        (d.blocks (d.shape.headIndex h), (tail d h).induced))) := by
  let _ := T.topology
  let e := OrderedCuspidalProductNondegeneracy.headTailBridge T d.shape h d.blocks
  let eL := (SmoothRep.mkIso (SmoothRep.universeLiftEquiv.{uF} (d.blocks (d.shape.headIndex h)))).symm
  exact ⟨e ≪≫ (generalLinearRankCast T _).mapIso
    ((T.binaryNormalizedProductFunctor _ _).mapIso (Iso.prod eL (Iso.refl (tail d h).induced)))⟩

/-- The endpoint condition restricts to the tail. -/
theorem tail_endpoint {n k : ℕ} (d : SegmentProductDatum.{uV,uF} T n) (h : d.length = k + 2)
    (hsep : ∀ i j : Fin d.length, i < j →
      (d.segments j).base ≠ ((d.segments i).last).twist 1) :
    ∀ i j : Fin (tail d h).length, i < j →
      ((tail d h).segments j).base ≠ (((tail d h).segments i).last).twist 1 := by
  intro i j hij
  apply hsep
  change (i.succ : ℕ) < (j.succ : ℕ)
  simpa using hij

/-- No segment in the tail begins just after the end of the first segment. -/
theorem head_endpoint {n k : ℕ} (d : SegmentProductDatum.{uV,uF} T n) (h : d.length = k + 2)
    (hsep : ∀ i j : Fin d.length, i < j →
      (d.segments j).base ≠ ((d.segments i).last).twist 1) :
    ∀ Δ ∈ List.ofFn (tail d h).segments,
      Δ.base ≠ ((d.segments (d.shape.headIndex h)).last).twist 1 := by
  intro Δ hΔ
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hΔ
  apply hsep
  change 0 < (j.succ : ℕ)
  simp

theorem ofFn_segments_eq_cons {n k : ℕ} (d : SegmentProductDatum.{uV,uF} T n)
    (h : d.length = k + 2) :
    List.ofFn d.segments =
      d.segments (d.shape.headIndex h) :: List.ofFn (tail d h).segments := by
  rw [List.ofFn_congr h, List.ofFn_succ]
  rfl

theorem cuspidalContent_eq {n : ℕ} (d : SegmentProductDatum.{uV,uF} T n) :
    d.multisegment.cuspidalContent =
      ((List.ofFn d.segments).map Segment.cuspidalContent).sum := by
  simp [SegmentProductDatum.multisegment, Multisegment.cuspidalContent]

end Langlands.AllFieldBZ.Classification.SegmentProductSplit

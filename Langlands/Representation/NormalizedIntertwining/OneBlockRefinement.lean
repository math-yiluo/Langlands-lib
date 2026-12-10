import Langlands.Representation.NormalizedIntertwining.GenericSegmentRangeKeys
import Langlands.Representation.Induction.SingleBlock
import Langlands.Representation.Classification.SupercuspidalInductionTransports
import Langlands.Representation.Classification.SegmentProductOrderedAssembly

/-!
# Every block as its own one-block refinement

A normalized product induced from a single block is that block, after the transport of
`Derivative.generalLinearRankCast` along the equality of ranks. In particular every block
`π i` of a family over the shape with blocks of sizes `n i + 1` is the product induced from the
one-block refinement `literalRefinementShape n (fun _ => 1) (fun i _ => n i)` with exponent zero.
This puts any family of blocks into the form of the refined data `(B, S, δ, v)` with
`|v| < 1/2`, as in the hypotheses of the Library's analysis of segment diagrams along
refinements.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open _root_.CategoryTheory GeneralLinear Geometric HarmonicAnalysis

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}

local notation "𝕋" => F.canonicalTopologicalData

section OneBlock

variable {m : ℕ} (n : Fin m → ℕ)

theorem oneBlock_sum : ∀ i, ∑ _l : Fin 1, (n i + 1) = n i + 1 := fun i => by simp

set_option maxHeartbeats 1000000 in
/-- A one-block normalized product is its block, after the rank transport. -/
theorem nonempty_oneBlockIso {N : ℕ} (C : BlockShape N) (hC : C.length = 1)
    (A : Blocks.{uF, max uF uV} 𝕋 C) (i : Fin C.length) :
    letI := (𝕋).topology
    Nonempty (((𝕋).normalizedProductInductionFunctor C).obj A ≅
      (Derivative.generalLinearRankCast 𝕋 (C.singleBlock_size hC i)).obj (A i)) := by
  let := (𝕋).topology
  exact ⟨SmoothRep.mkIso (((𝕋).singleBlockNormalizedProductEquiv C hC
    (fun j => (A j).representation) (fun j => (A j).isSmooth) i).trans
      (Classification.SegmentProductOrderedAssembly.rankCastEquiv 𝕋
        (C.singleBlock_size hC i) (A i)))⟩

set_option maxHeartbeats 1000000 in
/-- Every block is the product induced from itself as a single block, with exponent zero. -/
theorem nonempty_iso_oneBlock
    (π : letI := (𝕋).topology;
      ∀ i, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n i + 1) F.Carrier)) (i : Fin m) :
    Nonempty (π i ≅ (𝕋).twistedProductInduced
      (literalRefinementShape n (fun _ => 1) (fun i _ => n i) (oneBlock_sum n) i)
      (fun _ => π i) (fun _ => 0)) := by
  let := (𝕋).topology
  obtain ⟨e⟩ := nonempty_oneBlockIso.{uF, uV}
    (literalRefinementShape n (fun _ => 1) (fun i _ => n i) (oneBlock_sum n) i) rfl
    (fun _ => π i) ⟨0, Nat.one_pos⟩
  exact ⟨(((𝕋).twistedProductInducedZeroIso
    (literalRefinementShape n (fun _ => 1) (fun i _ => n i) (oneBlock_sum n) i)
    (fun _ => π i) (fun _ => 0) (fun _ => rfl)) ≪≫ e).symm⟩

theorem oneBlock_offsets : ∀ (i : Fin m) (l : Fin ((fun _ => 1 : Fin m → ℕ) i)),
    |(fun _ _ => 0 : ∀ i, Fin ((fun _ => 1 : Fin m → ℕ) i) → ℝ) i l| < 1 / 2 ∧
      (1 : ℝ) ≤ 1 - 2 * |(fun _ _ => 0 : ∀ i, Fin ((fun _ => 1 : Fin m → ℕ) i) → ℝ) i l| :=
  fun _ _ => by norm_num

end OneBlock

end Langlands.NormalizedIntertwining

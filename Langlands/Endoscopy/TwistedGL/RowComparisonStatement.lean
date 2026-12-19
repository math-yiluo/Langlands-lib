import Langlands.Endoscopy.TwistedGL.LanglandsProjection
import Langlands.Representation.NormalizedIntertwining.RefinementTargetEquiv

/-! # Intertwining a permutation of rows through their Langlands quotients -/

noncomputable section

namespace Langlands.Endoscopy.TwistedGL

open _root_.CategoryTheory GeneralLinear Geometric HarmonicAnalysis NormalizedIntertwining
  Classification

universe u v

section Projections

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {n : ℕ} (B : BlockShape n)
  (S : BlockRefinement B) (δ : ∀ i, Blocks.{u, max u v} F.canonicalTopologicalData (S i))
  (v : ∀ i, Fin (S i).length → ℝ) (J : Blocks.{u, max u v} F.canonicalTopologicalData B)

local notation "𝕋" => F.canonicalTopologicalData

/-- A map out of each real twisted product. -/
abbrev RowMaps :=
  ∀ i, letI := F.canonicalTopologicalData.topology
    (refinedBlocks 𝕋 B S δ v i).representation.IntertwiningMap (J i).representation

variable (q : RowMaps F B S δ v J)

set_option maxHeartbeats 900000 in
/-- Induce the row maps after inverse induction in stages. -/
def fromRows (t : Fin B.length → ℂ) :
    InducedMap 𝕋 (B.flatten S) (firstBlocks F B S δ) (refinedParameter B S v t) J t :=
  letI := F.canonicalTopologicalData.topology
  let Y := refinedBlocks 𝕋 B S δ v
  let e := refinementSourceEquiv 𝕋 B S Y δ v t (fun _ => Iso.refl _)
  (inducedBlockMap (T := 𝕋) (B := B) (π := Y) (π' := J) q t).comp e.symm.toIntertwiningMap

set_option maxHeartbeats 900000 in
/-- The same maps, in the order prescribed by the outer permutation. -/
def fromPermutedRows (σ : Equiv.Perm (Fin B.length)) (t : Fin B.length → ℂ) :
    InducedMap 𝕋 (permutedShape (B.flatten S) (refinedPermutation B S σ))
      (permutedBlocks (refinedPermutation B S σ) (firstBlocks F B S δ))
      (permutedParameter (refinedPermutation B S σ) (refinedParameter B S v t))
      (permutedBlocks σ J) (permutedParameter σ t) :=
  letI := F.canonicalTopologicalData.topology
  let Y := refinedBlocks 𝕋 B S δ v
  let e := refinementTargetEquiv 𝕋 B S σ Y δ v t (fun _ => Iso.refl _)
  (inducedBlockMap (T := 𝕋) (B := permutedShape B σ) (π := permutedBlocks σ Y)
    (π' := permutedBlocks σ J) (fun i => q (σ⁻¹ i)) (permutedParameter σ t)).comp
    e.symm.toIntertwiningMap

end Projections

set_option maxHeartbeats 1800000 in
/-- The normalized fine operator can be restricted to the row parameters.
Its composition with the permuted row maps equals the coarse operator
composed with the original row maps, after clearing denominators. -/
def RowComparisonStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {n : ℕ} (B : BlockShape n) (S : BlockRefinement B)
    (δ : ∀ i, Blocks.{u, max u v} F.canonicalTopologicalData (S i))
    (v : ∀ i, Fin (S i).length → ℝ) (J : Blocks.{u, max u v} F.canonicalTopologicalData B),
    letI := F.canonicalTopologicalData.topology
    TemperedRows F B S δ → (∀ i, StrictAnti (v i)) →
    (∀ i, IsIrreducibleQuotient (refinedBlocks F.canonicalTopologicalData B S δ v i).representation
      (J i).representation) →
    ∀ (σ : Equiv.Perm (Fin B.length)),
      let H := IsRestrictedPresentation (IsNormalizedPresentation.{u,v} F ψ ν (B := B.flatten S)
        (refinedPermutation B S σ) (firstBlocks F B S δ)) (refinedParameter B S v)
      (∃ P, H P) ∧
      ∀ (q : RowMaps F B S δ v J) P, H P → ∀ R,
        IsNormalizedPresentation.{u,v} F ψ ν (B := B) σ J R →
        ∀ t f, R.denAt t • fromPermutedRows F B S δ v J q σ t (P.num t f) =
          P.denAt t • R.num t (fromRows F B S δ v J q t f)

end Langlands.Endoscopy.TwistedGL

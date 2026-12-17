import Langlands.Representation.NormalizedIntertwining.RefinedLocalImage
import Langlands.Representation.NormalizedIntertwining.TemperedHolomorphy

/-! # Induction of the row quotients in the twisted GL standard module -/

noncomputable section

namespace Langlands.Endoscopy.TwistedGL

open _root_.CategoryTheory GeneralLinear Geometric HarmonicAnalysis NormalizedIntertwining

universe uF uV

section Rows

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)
  {N : ℕ} (B : BlockShape N) (S : BlockRefinement B)
  (δ : ∀ g, Blocks.{uF, max uF uV} F.canonicalTopologicalData (S g))
  (σ : ∀ g, Equiv.Perm (Fin (S g).length)) (v : ∀ g, Fin (S g).length → ℝ)

local notation "T" => F.canonicalTopologicalData

/-- The untwisted inducing representations on the individual weight spaces. -/
def TemperedRows : Prop :=
  ∀ g j, letI := F.canonicalTopologicalData.topology
    Representation.IsIrreducible (δ g j).representation ∧ (δ g j).IsAdmissible ∧
      F.canonicalTopologicalData.IsTempered (δ g j).representation

/-- Presentations of the inner operators, one for each outer block. -/
abbrev RowFamilies :=
  ∀ g, RationalFamily (δ g) (permutedBlocks (σ g) (δ g)) id (permutedParameter (σ g))

/-- Normalization and regularity at the real exponents in each row. -/
def RegularRows
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar T ψ) (Q : RowFamilies F B S δ σ) : Prop :=
  ∀ g, IsNormalizedPresentation F ψ ν (σ g) (δ g) (Q g) ∧
    (Q g).IsRegularAt (fun j => (v g j : ℂ))

variable (Q : RowFamilies F B S δ σ) (t : Fin B.length → ℂ)

set_option maxHeartbeats 800000 in
/-- From the refined induction to the induction of the images, by induction in stages
and the corestrictions to the images of the individual row operators. -/
def rowQuotient :
    InducedMap T (B.flatten S) (Parabolic.flattenedSmoothFamily F T B S δ)
      (flatParameter B S (shiftedInner B S v t)) (localImage T B S δ σ v Q) t :=
  letI := F.canonicalTopologicalData.topology
  let e := refinementSourceEquiv T B S (refinedBlocks T B S δ v) δ v t (fun _ => Iso.refl _)
  let q := localImageQuotMap.{uF, uV} T B S δ σ v Q t
  let a := q.comp e.symm.toIntertwiningMap
  a

set_option maxHeartbeats 800000 in
/-- Inclusion of the induced images into the refined target, with the block labels
transported to those of the block-diagonal permutation. -/
def rowEmbedding :
    InducedMap T B (localImage T B S δ σ v Q) t
      (permutedBlocks (blockDiagonalPermutation B S σ)
        (Parabolic.flattenedSmoothFamily F T B S δ))
      (permutedParameter (blockDiagonalPermutation B S σ)
        (flatParameter B S (shiftedInner B S v t))) :=
  letI := F.canonicalTopologicalData.topology
  let e := blockDiagonalTargetCast T B S δ σ (shiftedInner B S v t)
  let j := localImageEmbedding.{uF, uV} T B S δ σ v Q t
  let a := e.toIntertwiningMap.comp j
  a

end Rows

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
/-- The first quotient map of AGIKMS §3.3, in the generality of a permutation
inside each row. Reversing each row gives the operator for `w₁`. -/
def RowQuotientStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {N : ℕ} (B : BlockShape N) (S : BlockRefinement B)
    (δ : ∀ g, Blocks.{uF, max uF uV} F.canonicalTopologicalData (S g))
    (σ : ∀ g, Equiv.Perm (Fin (S g).length)) (v : ∀ g, Fin (S g).length → ℝ),
    TemperedRows F B S δ → (∀ g, Antitone (v g)) →
    (∃ Q, RegularRows F B S δ σ v ψ ν Q) ∧
    ∀ Q, RegularRows F B S δ σ v ψ ν Q → ∀ t : Fin B.length → ℂ,
      letI := F.canonicalTopologicalData.topology
      let q := rowQuotient.{uF, uV} F B S δ σ v Q t
      let j := rowEmbedding.{uF, uV} F B S δ σ v Q t
      let a := Representation.IntertwiningMap.comp j q
      Function.Surjective q ∧ Function.Injective j ∧
      IsNormalizedValue F ψ ν (blockDiagonalPermutation B S σ)
        (Parabolic.flattenedSmoothFamily F F.canonicalTopologicalData B S δ)
        (flatParameter B S (shiftedInner B S v t)) a

end Langlands.Endoscopy.TwistedGL

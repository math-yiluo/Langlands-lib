import Langlands.Endoscopy.GenericIntertwining.ClassicalCorootLabels
import Langlands.Endoscopy.GenericIntertwining.PadicClassical

/-! # Split classical parameters from standard blocks -/

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalWeight ClassicalPinned ArthurNormalization Parameter LiftScalar
open _root_.Langlands.LocalFactor _root_.Langlands.LocalFactor.CommonClosure
open _root_.Langlands.LocalFactor.CommonClosureWeilDeligne
open _root_.Langlands.LocalFactor.NonabelianSystem.DeligneHenniart
open scoped Classical

universe u v

namespace ArtinBlocks

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {k : Kind} {n : ℕ}

/-- Diagonals of the standard blocks at a common element of the Weil group. -/
def StandardDiagonals (L : Levi k n)
    (X : Weight n → Σ d : ℕ, LRep .nonarchimedean (ClassicalReflection.Tower.base F) d)
    (g : ClassicalReflection.Tower.base F) (τ : Lattice n →+ Additive ℂˣ) : Prop :=
  ∀ χ ∈ standardWeights L, IndexedDiagonal ((X χ).2.val (g,1))
    (fun i : ↥(standardLines L χ) => ((τ i.val).toMul : ℂ))

/-- The standard block opposite a positive-level coordinate has the
contragredient parameter class. -/
def OppositeBlocks (L : Levi k n)
    (X : Weight n → Σ d : ℕ, LRep .nonarchimedean (ClassicalReflection.Tower.base F) d) : Prop :=
  ∀ i, 0 < L.level i → let χ := restrict L (axis i)
    ∃ Z : LRep .nonarchimedean (ClassicalReflection.Tower.base F) (X χ).1,
      X (-χ) = ⟨_, Z⟩ ∧ lClassOf Z = lClassOf (dualL (X χ).2)

end ArtinBlocks

open ArtinBlocks

/-- Realize the split parameter of the returning fibres directly from the
block pairs, preserving the specified pairs and the specified torus. -/
def PadicSplitBlocksStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (e : ReciprocityFamily F)
    (ψ : AdditiveCharacter F (baseExtension F)) (w : ClassicalReflection.Tower.base F),
    reciprocityUnits F e (baseExtension F) w = -1 →
  ∀ {k : Kind} {n : ℕ} (L : Levi k n), k ≠ .linear → L.Standard →
    (∀ α, L.galois.act α = α) → ∀ P : Path (Weight n), P.P₁ = positiveWeights L →
  ∀ (X : Weight n → Σ d : ℕ, LRep .nonarchimedean (ClassicalReflection.Tower.base F) d)
    (pair : Weight n → Pair.{u,v} F (baseExtension F)), BlockPairs L X pair →
    (∀ β, (pair β).toFiniteRepresentation.IsContinuous) → OppositeBlocks L X →
  ∀ τ : Lattice n →+ Additive ℂˣ, StandardDiagonals L X w⁻¹ τ →
    ∃ J : PadicClassical.Parameter.{u,v} ψ w L P,
      J.splitting = .split ∧ J.pair = pair ∧ J.torus = τ

end Langlands.Endoscopy.GenericIntertwining

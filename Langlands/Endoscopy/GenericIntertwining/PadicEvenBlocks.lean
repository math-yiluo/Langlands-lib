import Langlands.Endoscopy.GenericIntertwining.PadicSplitBlocks
import Langlands.Endoscopy.GenericIntertwining.QuadraticRootBasis

/-! # Standard blocks for a nonsplit even orthogonal diagram -/

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalWeight ClassicalPinned ArthurNormalization Parameter LiftScalar
open _root_.Langlands.LocalFactor _root_.Langlands.LocalFactor.CommonClosure
open _root_.Langlands.LocalFactor.CommonClosureWeilDeligne
open _root_.Langlands.LocalFactor.NonabelianSystem.DeligneHenniart
open scoped Classical

universe u v

namespace ArtinBlocks

/-- The positive standard axis over the flipped coordinate carries the extra
quadratic character in the triangular diagonal. -/
def EvenDiagonals {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {n : ℕ}
    (L : Levi .even n) (l : Fin n)
    (X : Weight n → Σ d : ℕ, LRep .nonarchimedean (ClassicalReflection.Tower.base F) d)
    (η : ClassicalReflection.Tower.base F →ₜ* ℂˣ) (g : ClassicalReflection.Tower.base F)
    (τ : Lattice n →+ Additive ℂˣ) : Prop :=
  ∀ χ ∈ standardWeights L, IndexedDiagonal ((X χ).2.val (g,1))
    (fun i : ↥(standardLines L χ) => ((τ i.val).toMul : ℂ) *
      (SignedOrbit.character η (decide (0 < i.val l)) g : ℂ))

end ArtinBlocks

open ArtinBlocks

/-- Realize the parameter for the even orthogonal diagram with one sign flip,
using the signed standard diagonals at the inverse lift of minus one. -/
def PadicEvenBlocksStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (e : ReciprocityFamily F)
    (ψ : AdditiveCharacter F (baseExtension F)) (w : ClassicalReflection.Tower.base F),
    reciprocityUnits F e (baseExtension F) w = -1 →
  ∀ (S : PadicClassical.Splitting F (baseExtension F) ψ), S ≠ .split →
  ∀ {n : ℕ} (L : Levi .even n) (l : Fin n), L.Standard →
    (∀ α i, L.galois.act α i = if i = l then -α i else α i) →
  ∀ P : Path (Weight n), P.P₁ = positiveWeights L →
  ∀ (X : Weight n → Σ d : ℕ, LRep .nonarchimedean (ClassicalReflection.Tower.base F) d)
    (pair : Weight n → Pair.{u,v} F (baseExtension F)), BlockPairs L X pair →
    (∀ β, (pair β).toFiniteRepresentation.IsContinuous) → OppositeBlocks L X →
  ∀ τ : Lattice n →+ Additive ℂˣ, EvenDiagonals L l X S.sign w⁻¹ τ →
    ∃ J : PadicClassical.Parameter.{u,v} ψ w L P,
      J.splitting = S ∧ J.pair = pair ∧ J.torus = τ

end Langlands.Endoscopy.GenericIntertwining

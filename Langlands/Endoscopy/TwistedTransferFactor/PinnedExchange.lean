import Langlands.Endoscopy.TwistedTransferFactor.SplitExchange
import Langlands.Endoscopy.Classification.AubertSource

/-! # The split signed twist in the classification coordinates -/

noncomputable section
open CategoryTheory AlgebraicGeometry CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.TwistedTransferFactor
open Langlands.GroupScheme SimultaneousTransfer Classification.PrincipalCuts
universe u

namespace PinnedExchange
variable (n : ℕ) (F : Type u) [Field F]

/-- The two ordered projections at the split place. -/
abbrev source := SplitGL.scheme n F ⊗ SplitGL.scheme n F

/-- Split conjugate inverse transpose, using the signed classification automorphism. -/
def action : source n F ≅ source n F := Exchange.twist (SplitGL.pinned n F)

/-- Matrix coordinates before changing the second frame. -/
def coordinates : rationalPoints (source n F) ≃*
    Langlands.GeneralLinear n F × Langlands.GeneralLinear n F :=
  let e := GroupScheme.GeneralLinear.rationalPointsEquiv n (CommRingCat.of F)
  (Exchange.pair (SplitGL.scheme n F) (SplitGL.scheme n F)).trans (e.prodCongr e)

/-- Apply the signed inverse transpose in the second coordinate alone. -/
def cycle : rationalPoints (source n F) ≃*
    Langlands.GeneralLinear n F × Langlands.GeneralLinear n F :=
  (coordinates n F).trans ((MulEquiv.refl _).prodCongr (glTwist (1 : F ≃ₐ[F] F) n (one_mul _)))

/-- The matrix of the first projection of the exchange norm. -/
def norm (p : rationalPoints (source n F)) : Langlands.GeneralLinear n F :=
  GroupScheme.GeneralLinear.rationalPointsEquiv n (CommRingCat.of F)
    (Exchange.norm (SplitGL.pinned n F) p)

end PinnedExchange

open PinnedExchange

/-- In the second frame the scheme twist acts on points by pure exchange.
The ordered product gives a surjective map that detects rational conjugacy. -/
def PinnedExchangeStatement : Prop :=
  ∀ (n : ℕ) (F : Type u) [Field F],
    InvolutiveGroup (action n F) ∧
    (∀ [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F],
      FiniteGeometricOuterOrder (action n F)) ∧
    (∀ p : rationalPoints (source n F),
      let p' := rationalPoints.mapEquiv (action n F) p
      let z := coordinates n F p
      coordinates n F p' = splitGLTwist n F z ∧
      cycle n F p' = (cycle n F p).swap ∧
      norm n F p = z.1 * Shimura.KottwitzDual.twist n F z.2 ∧
      norm n F p = (cycle n F p).1 * (cycle n F p).2) ∧
    Function.Surjective (norm n F) ∧
    ∀ p q : rationalPoints (source n F),
      (∃ x, (rationalTwist (action n F)).conj x p = q) ↔
        ∃ y : Langlands.GeneralLinear n F, y⁻¹ * norm n F p * y = norm n F q

end Langlands.Endoscopy.TwistedTransferFactor

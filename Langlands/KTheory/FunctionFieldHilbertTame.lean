import Langlands.KTheory.CurvePlaceTameCompletion
import Langlands.KTheory.CurvePlaceHilbertSymbol
import Langlands.KTheory.HilbertNormResidueTameProof
import Mathlib.Algebra.FiniteSupport.Basic

/-!
# The tame formula for the local Hilbert factors of a function field

For a function field `F` over a finite field `k` containing a primitive `n`-th root of unity,
the reduction of each local Hilbert factor `curvePlaceHilbertSymbol hζ v a b` is the
inverse tame symbol at `v` raised to `(q_v - 1) / n`, and the factors have finite support.
-/

namespace Langlands.KTheory

open Langlands.Global Langlands.ClassFieldTheory.Local ValuativeRel

universe u

/-- The reductions of the local arithmetic Hilbert factors are the powers of the inverse tame
symbols, and the factors have finite support. -/
theorem functionFieldHilbert_tame {k F : Type u} [Field k] [Field F] [Algebra k F] [Finite k]
    [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] [FunctionField k F]
    {n : ℕ} [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (a b : Fˣ) :
    (∀ v : AlgebraicCurve.Place k F,
      let E := curvePlaceCompletion v
      rootsOfUnityReduction
        (rootsOfUnityEquivOfPrimitiveRoots (algebraMap F E).injective hζ
          (curvePlaceHilbertSymbol hζ v a b)) =
        Units.map (curvePlaceValuativeResidueEquiv v).toMonoidHom
          ((curvePlaceTameSymbol v a b)⁻¹ ^ ((Nat.card v.ResidueField - 1) / n))) ∧
    Function.HasFiniteMulSupport
      (fun v : AlgebraicCurve.Place k F => curvePlaceHilbertSymbol hζ v a b) := by
  have hformula : ∀ v : AlgebraicCurve.Place k F,
      let E := curvePlaceCompletion v
      rootsOfUnityReduction
        (rootsOfUnityEquivOfPrimitiveRoots (algebraMap F E).injective hζ
          (curvePlaceHilbertSymbol hζ v a b)) =
        Units.map (curvePlaceValuativeResidueEquiv v).toMonoidHom
          ((curvePlaceTameSymbol v a b)⁻¹ ^ ((Nat.card v.ResidueField - 1) / n)) := by
    intro v
    let E := curvePlaceCompletion v
    let f := Units.map (algebraMap F E).toMonoidHom
    let hζv := primitiveRoots_curvePlaceCompletion_nonempty hζ v
    let hn := curvePlaceCompletionResidueField_natCast_ne_zero hζ v
    let transport := Units.map (discreteResidueEquiv E).toMonoidHom
    let w := discreteLocalValuation E
    have hHilbert : hilbertNormResidue hζv (f a) (f b) =
        tameResiduePower hn hζv ((transport (tameSymbol w (f a) (f b)))⁻¹) :=
      hilbertNormResidue_tame hn hζv (f a) (f b)
    have heq : rootsOfUnityEquivOfPrimitiveRoots (algebraMap F E).injective hζ
        (curvePlaceHilbertSymbol hζ v a b) = hilbertNormResidue hζv (f a) (f b) := by
      unfold curvePlaceHilbertSymbol
      exact MulEquiv.apply_symm_apply _ _
    dsimp only
    rw [heq, hHilbert, rootsOfUnityReduction_tameResiduePower]
    dsimp only [transport, w]
    rw [← curvePlaceTameSymbol_completion v a b, curvePlaceValuativeResidue_natCard,
      map_pow, map_inv]
  refine ⟨hformula, (curvePlaceTameSymbol_support_finite a b).subset ?_⟩
  intro v hv
  contrapose! hv
  change ¬ curvePlaceTameSymbol v a b ≠ 1 at hv
  change ¬ curvePlaceHilbertSymbol hζ v a b ≠ 1
  rw [not_not] at hv ⊢
  apply (rootsOfUnityEquivOfPrimitiveRoots
    (algebraMap F (curvePlaceCompletion v)).injective hζ).injective
  apply rootsOfUnityReduction_injective (curvePlaceCompletionResidueField_natCast_ne_zero hζ v)
  simpa only [hv, inv_one, one_pow, map_one] using hformula v

end Langlands.KTheory

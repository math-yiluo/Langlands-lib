import Langlands.Global.CurvePlaceLocalExtension
import Langlands.KTheory.CurvePlaceHilbertSymbol
import Langlands.KTheory.HilbertNormResidueNormProof

/-!
# Hilbert symbols over the places above a curve place

For a finite separable extension `L/K` of function fields over a finite field and
a place `p` of `K`, the product of the local Hilbert symbols `(a, b)_q` over the
places `q` of `L` above `p` is the symbol `(N_{L/K} a, b)_p`, for `a` a unit of
`L` and `b` a unit of `K`.
-/

noncomputable section

universe u

open IsDedekindDomain ValuativeRel Langlands.Global Langlands.LocalClassField
open scoped Langlands.Global.CurvePlaceCompletionExtension

namespace Langlands.KTheory

section Multiplicative

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]

/-- The arithmetic Hilbert symbol as a homomorphism in its first entry. -/
def hilbertNormResidueLeft (hζ : (primitiveRoots n F).Nonempty) (b : Fˣ) :
    Fˣ →* rootsOfUnity n F where
  toFun a := hilbertNormResidue hζ a b
  map_one' := by simp only [hilbertNormResidue, map_one]
  map_mul' a a' := by simp only [hilbertNormResidue, map_mul]

@[simp]
theorem hilbertNormResidueLeft_apply (hζ : (primitiveRoots n F).Nonempty) (a b : Fˣ) :
    hilbertNormResidueLeft hζ b a = hilbertNormResidue hζ a b := rfl

end Multiplicative

open CurvePlaceCompletionExtension CurvePlaceLocalExtension

variable {k K L : Type u} [Field k] [Finite k] [Field K] [Field L]
  [Algebra k K] [Algebra k L] [Algebra K L] [FiniteDimensional K L]
  [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K]
  [Algebra (RatFunc k) L] [IsScalarTower k (RatFunc k) L] [FunctionField k L]
  [IsScalarTower k K L] {n : ℕ} [NeZero n]

/-- The symbol at one upper place is the image of the lower symbol of the local norm. -/
theorem curvePlaceHilbertSymbol_above [Algebra.IsSeparable K L]
    (hζ : (primitiveRoots n K).Nonempty) (hζL : (primitiveRoots n L).Nonempty)
    (p : AlgebraicCurve.Place k K) (q : CurvePlacesAbove k L p) (a : Lˣ) (b : Kˣ) :
    curvePlaceHilbertSymbol hζL q.1 a (Units.map (algebraMap K L : K →* L) b) =
      restrictRootsOfUnity (algebraMap K L) n
        ((rootsOfUnityEquivOfPrimitiveRoots (algebraMap K (curvePlaceCompletion p)).injective
            hζ).symm
          (hilbertNormResidue (primitiveRoots_curvePlaceCompletion_nonempty hζ p)
            (normUnits (curvePlaceCompletion p) (curvePlaceCompletion q.1)
              (Units.map (algebraMap L (curvePlaceCompletion q.1)) a))
            (Units.map (algebraMap K (curvePlaceCompletion p) : K →* curvePlaceCompletion p) b))) := by
  have : Algebra.IsSeparable (curvePlaceCompletion p) (curvePlaceCompletion q.1) :=
    isSeparable p q
  have hb : Units.map (algebraMap L (curvePlaceCompletion q.1))
        (Units.map (algebraMap K L : K →* L) b) =
      Units.map (algebraMap (curvePlaceCompletion p) (curvePlaceCompletion q.1) :
          curvePlaceCompletion p →* curvePlaceCompletion q.1)
        (Units.map (algebraMap K (curvePlaceCompletion p) : K →* curvePlaceCompletion p) b) := by
    apply Units.ext
    simp only [Units.coe_map, MonoidHom.coe_ofClass]
    rw [RingHom.algebraMap_toAlgebra, completionMap_algebraMap]
  apply Subtype.ext
  apply Units.ext
  apply (algebraMap L (curvePlaceCompletion q.1)).injective
  have h1 := algebraMap_curvePlaceHilbertSymbol hζL q.1 a
    (Units.map (algebraMap K L : K →* L) b)
  simp only [RingHom.toMonoidHom_eq_coe] at h1
  have h2 := hilbertNormResidueNorm (curvePlaceCompletion p) (curvePlaceCompletion q.1) n
    (primitiveRoots_curvePlaceCompletion_nonempty hζ p) (primitiveRoots_curvePlaceCompletion_nonempty hζL q.1)
    (Units.map (algebraMap L (curvePlaceCompletion q.1)) a)
    (Units.map (algebraMap K (curvePlaceCompletion p) : K →* curvePlaceCompletion p) b)
  simp only [RingHom.toMonoidHom_eq_coe] at h2
  rw [h1, hb, h2,restrictRootsOfUnity_coe_apply,
    ← IsScalarTower.algebraMap_apply K L (curvePlaceCompletion q.1),
    IsScalarTower.algebraMap_apply K (curvePlaceCompletion p) (curvePlaceCompletion q.1),
    rootsOfUnityEquivOfPrimitiveRoots_symm_apply]

/-- The product of the symbols at the places above `p` is the image of the symbol at
`p` of the global norm. -/
theorem prod_curvePlaceHilbertSymbol_above [Algebra.IsSeparable K L]
    (hζ : (primitiveRoots n K).Nonempty) (hζL : (primitiveRoots n L).Nonempty)
    (p : AlgebraicCurve.Place k K) (a : Lˣ) (b : Kˣ) :
    ∏ q : CurvePlacesAbove k L p,
        curvePlaceHilbertSymbol hζL q.1 a (Units.map (algebraMap K L : K →* L) b) =
      restrictRootsOfUnity (algebraMap K L) n
        (curvePlaceHilbertSymbol hζ p (normUnits K L a) b) := by
  simp_rw [curvePlaceHilbertSymbol_above hζ hζL p _ a b, ← map_prod,
    ← hilbertNormResidueLeft_apply, ← map_prod]
  have hN : ∏ q : CurvePlacesAbove k L p,
      normUnits (curvePlaceCompletion p) (curvePlaceCompletion q.1)
        (Units.map (algebraMap L (curvePlaceCompletion q.1)) a) =
      Units.map (algebraMap K (curvePlaceCompletion p)) (normUnits K L a) := by
    apply Units.ext
    rw [Units.coe_prod]
    simp only [normUnits, Units.coe_map, MonoidHom.coe_ofClass]
    exact (algebraMap_norm_eq_prod p (a : L)).symm
  rw [hN]
  rfl

end Langlands.KTheory

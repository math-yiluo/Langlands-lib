import Langlands.KTheory.FunctionFieldHilbertNormFiber
import Langlands.Global.ArithmeticExceptionalSets
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.FiniteSupport.Basic

/-!
# Reduction of the function-field product formula to the rational field

A finite product over the places of `L` can be computed fiberwise over the places of a
subfield `K` with `L/K` finite. For a function field `F` separable over its rational
subfield `k(t)`, the product of the symbols `(a, t)_w` over the places of `F` is the image
of the product of the symbols `(N a, X)_v` over the places of `k(X)`.
-/

noncomputable section

universe u

open Langlands.Global Langlands.LocalClassField

namespace Langlands.KTheory

section Regroup

variable {k K L : Type u} [Field k] [Field K] [Field L]
  [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L] [FiniteDimensional K L]

/-- The inclusion of the upper places above `v` into all places of `L`. -/
def curvePlacesAboveEmbedding (v : AlgebraicCurve.Place k K) :
    CurvePlacesAbove k L v ↪ AlgebraicCurve.Place k L :=
  ⟨fun q => q.1, fun _ _ h => Subtype.ext h⟩

/-- The upper places above `v` as a finite set of places of `L`. -/
def curvePlacesAboveFinset (v : AlgebraicCurve.Place k K) :
    Finset (AlgebraicCurve.Place k L) :=
  (Finset.univ : Finset (CurvePlacesAbove k L v)).map (curvePlacesAboveEmbedding v)

theorem mem_curvePlacesAboveFinset (v : AlgebraicCurve.Place k K)
    (w : AlgebraicCurve.Place k L) :
    w ∈ curvePlacesAboveFinset v ↔ curvePlaceRestriction w = v := by
  constructor
  · intro hw
    obtain ⟨q, -, rfl⟩ := Finset.mem_map.mp hw
    exact (curvePlaceRestriction_eq_iff _ _).mpr q.2
  · intro h
    exact Finset.mem_map.mpr
      ⟨(⟨w, (curvePlaceRestriction_eq_iff _ _).mp h⟩ : CurvePlacesAbove k L v),
        Finset.mem_univ _, rfl⟩

/-- A finitely supported product over the places of `L` is the product over the places of
`K` of the finite products over the places above them. -/
theorem finprod_eq_finprod_curvePlacesAbove {G : Type*} [CommMonoid G]
    (f : AlgebraicCurve.Place k L → G) (hf : Function.HasFiniteMulSupport f) :
    ∏ᶠ w, f w = ∏ᶠ v : AlgebraicCurve.Place k K, ∏ q : CurvePlacesAbove k L v, f q.1 := by
  classical
  let s : Finset (AlgebraicCurve.Place k L) := Set.Finite.toFinset hf
  have hs : Function.mulSupport f ⊆ ↑s := fun x hx => (Set.Finite.mem_toFinset hf).mpr hx
  have hg : (Function.mulSupport fun v : AlgebraicCurve.Place k K =>
      ∏ q : CurvePlacesAbove k L v, f q.1) ⊆ ((s.image (curvePlaceRestriction (K := K))) : Set (AlgebraicCurve.Place k K)) := by
    intro v hv
    obtain ⟨q, -, hq⟩ := Finset.exists_ne_one_of_prod_ne_one hv
    rw [Finset.coe_image]
    exact ⟨q.1, hs hq, (curvePlaceRestriction_eq_iff _ _).mpr q.2⟩
  rw [finprod_eq_prod_of_mulSupport_subset f hs, finprod_eq_prod_of_mulSupport_subset _ hg,
    ← Finset.prod_fiberwise_of_maps_to (g := curvePlaceRestriction (K := K))
      (t := s.image (curvePlaceRestriction (K := K))) (fun w hw => Finset.mem_image_of_mem _ hw)]
  refine Finset.prod_congr rfl fun v _ => ?_
  have hmap : ∏ q : CurvePlacesAbove k L v, f q.1 = ∏ w ∈ curvePlacesAboveFinset v, f w := by
    rw [curvePlacesAboveFinset]
    exact (Finset.prod_map Finset.univ (curvePlacesAboveEmbedding v) f).symm
  rw [hmap]
  apply Finset.prod_subset
  · intro w hw
    rw [Finset.mem_filter] at hw
    exact (mem_curvePlacesAboveFinset v w).mpr hw.2
  · intro w hw hw'
    have hws : w ∉ s := fun h =>
      hw' (Finset.mem_filter.mpr ⟨h, (mem_curvePlacesAboveFinset v w).mp hw⟩)
    by_contra h
    exact hws (hs h)

end Regroup

section Core

variable {k F : Type u} [Field k] [Finite k] [Field F] [Algebra k F]
  [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] [FunctionField k F]
  {n : ℕ} [NeZero n]

/-- The rational variable as a unit. -/
def ratFuncXUnit (k : Type u) [Field k] : (RatFunc k)ˣ :=
  Units.mk0 RatFunc.X RatFunc.X_ne_zero

/-- For `F` separable over its rational subfield, the product of the symbols `(a, t)_w`
over the places of `F` is the image of the product of `(N a, X)_v` over the places of
`k(X)`. -/
theorem finprod_curvePlaceHilbertSymbol_ratFunc [Algebra.IsSeparable (RatFunc k) F]
    (hζ : (primitiveRoots n (RatFunc k)).Nonempty) (hζF : (primitiveRoots n F).Nonempty)
    (a : Fˣ)
    (hfin : Function.HasFiniteMulSupport fun w : AlgebraicCurve.Place k F =>
      curvePlaceHilbertSymbol hζF w a
        (Units.map (algebraMap (RatFunc k) F : RatFunc k →* F) (ratFuncXUnit k)))
    (hfinK : Function.HasFiniteMulSupport fun v : AlgebraicCurve.Place k (RatFunc k) =>
      curvePlaceHilbertSymbol hζ v (normUnits (RatFunc k) F a) (ratFuncXUnit k)) :
    ∏ᶠ w : AlgebraicCurve.Place k F,
        curvePlaceHilbertSymbol hζF w a
          (Units.map (algebraMap (RatFunc k) F : RatFunc k →* F) (ratFuncXUnit k)) =
      restrictRootsOfUnity (algebraMap (RatFunc k) F) n
        (∏ᶠ v : AlgebraicCurve.Place k (RatFunc k),
          curvePlaceHilbertSymbol hζ v (normUnits (RatFunc k) F a) (ratFuncXUnit k)) := by
  rw [finprod_eq_finprod_curvePlacesAbove (K := RatFunc k) _ hfin,
    MonoidHom.map_finprod _ hfinK]
  exact finprod_congr fun v => prod_curvePlaceHilbertSymbol_above hζ hζF v a _

end Core

end Langlands.KTheory

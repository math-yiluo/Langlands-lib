import Langlands.KTheory.FunctionFieldHilbertProductProof
import Langlands.KTheory.HilbertNormResidueSteinbergProof
import Langlands.KTheory.HilbertNormResidueTameProof
import Langlands.Global.CurvePlaceAdeleDiagonal

/-! # The Hilbert symbols of a function field as Steinberg symbols on its completions

For a function field `F` over a finite field `k` containing a primitive `n`-th root of unity,
the local Hilbert symbols at the places of `F` are Steinberg symbols on the completions of `F`
with values in the group of `n`-th roots of unity of `F`. Every one of them is trivial on the
local units, every element of `Fˣ` is a local unit at almost all places, and their product over
all places is trivial on pairs of elements of `Fˣ`. -/

noncomputable section

namespace Langlands.KTheory

open Langlands.Global Langlands.ClassFieldTheory.Local ValuativeRel Filter

universe u

variable {k F : Type u} [Field k] [Field F] [Algebra k F] [Finite k]
  [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] [FunctionField k F]
  {n : ℕ} [NeZero n]

/-- The units of the completion of a function field at a place: the unit group of the
valuation ring of the normalized valuation. -/
def curvePlaceUnits (v : AlgebraicCurve.Place k F) : Subgroup (curvePlaceCompletion v)ˣ :=
  (discreteLocalValuation (curvePlaceCompletion v)).valuationSubring.unitGroup

/-- A unit of the completion at a place is a local unit exactly when its adic valuation is
one. -/
theorem mem_curvePlaceUnits_iff {v : AlgebraicCurve.Place k F} (a : (curvePlaceCompletion v)ˣ) :
    a ∈ curvePlaceUnits v ↔ Valued.v (a : curvePlaceCompletion v) = 1 := by
  have key (x y : curvePlaceCompletion v) :
      discreteLocalValuation (curvePlaceCompletion v) x ≤
          discreteLocalValuation (curvePlaceCompletion v) y ↔
        Valued.v x ≤ Valued.v y :=
    (Valuation.vle_iff_le (discreteLocalValuation (curvePlaceCompletion v))).symm.trans
      (curvePlaceCompletion_vle_iff v x y)
  have h1 := key (a : curvePlaceCompletion v) 1
  have h2 := key 1 (a : curvePlaceCompletion v)
  rw [map_one, map_one] at h1 h2
  rw [curvePlaceUnits, Valuation.mem_unitGroup_iff, le_antisymm_iff, le_antisymm_iff, h1, h2]

/-- The image in the completion at `v` of an element of `Fˣ` which is integral at `v` together
with its inverse is a local unit. -/
theorem units_map_algebraMap_mem_curvePlaceUnits (v : AlgebraicCurve.Place k F) {a : Fˣ}
    (ha : (a : F) ∈ v.toValuationSubring) (hai : (a : F)⁻¹ ∈ v.toValuationSubring) :
    Units.map (algebraMap F (curvePlaceCompletion v)).toMonoidHom a ∈ curvePlaceUnits v := by
  have h1 : Valued.v (algebraMap F (curvePlaceCompletion v) (a : F)) ≤ 1 :=
    (curvePlaceCompletion_mem_integers_iff v (a : F)).mpr ha
  have h2 : Valued.v (algebraMap F (curvePlaceCompletion v) (a : F)⁻¹) ≤ 1 :=
    (curvePlaceCompletion_mem_integers_iff v (a : F)⁻¹).mpr hai
  have h0 : Valued.v (algebraMap F (curvePlaceCompletion v) (a : F)) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr ((map_ne_zero _).mpr a.ne_zero)
  rw [map_inv₀, map_inv₀, inv_le_one₀ (pos_iff_ne_zero.mpr h0)] at h2
  rw [mem_curvePlaceUnits_iff]
  exact le_antisymm h1 h2

/-- **Every element of `Fˣ` is a local unit at almost all places.** -/
theorem eventually_units_map_mem_curvePlaceUnits (a : Fˣ) :
    ∀ᶠ v : AlgebraicCurve.Place k F in cofinite,
      Units.map (algebraMap F (curvePlaceCompletion v)).toMonoidHom a ∈ curvePlaceUnits v := by
  rw [eventually_cofinite]
  refine ((curvePlaceFinitePoles k F (a : F)).union
    (curvePlaceFinitePoles k F (a : F)⁻¹)).subset ?_
  intro v hv
  by_contra hi
  rw [Set.mem_union, not_or] at hi
  exact hv (units_map_algebraMap_mem_curvePlaceUnits v (by_contra fun h => hi.1 h)
    (by_contra fun h => hi.2 h))

/-- **The Hilbert symbol at a place of a function field as a Steinberg symbol.** The
arithmetic Hilbert norm-residue symbol of the completion of `F` at `v`, with values carried
back to the `n`-th roots of unity of `F`. -/
def curvePlaceSteinbergSymbol (hζ : (primitiveRoots n F).Nonempty)
    (v : AlgebraicCurve.Place k F) :
    SteinbergSymbol (curvePlaceCompletion v) (rootsOfUnity n F) where
  toFun a b :=
    (curvePlaceRootsOfUnityEquiv hζ v).symm
      (hilbertNormResidue (primitiveRoots_curvePlaceCompletion_nonempty hζ v) a b)
  map_mul_left' a₁ a₂ b := by rw [hilbertNormResidue_mul_left, map_mul]
  map_mul_right' a b₁ b₂ := by rw [hilbertNormResidue_mul_right, map_mul]
  steinberg' a b h := by rw [hilbertNormResidue_steinberg _ a b h, map_one]

/-- On the images of elements of `Fˣ` the Steinberg symbol at a place is the local Hilbert
factor of the function field. -/
theorem curvePlaceSteinbergSymbol_algebraMap (hζ : (primitiveRoots n F).Nonempty)
    (v : AlgebraicCurve.Place k F) (a b : Fˣ) :
    curvePlaceSteinbergSymbol hζ v
        (Units.map (algebraMap F (curvePlaceCompletion v)).toMonoidHom a)
        (Units.map (algebraMap F (curvePlaceCompletion v)).toMonoidHom b) =
      curvePlaceHilbertSymbol hζ v a b := by
  apply Subtype.ext
  apply Units.ext
  apply (algebraMap F (curvePlaceCompletion v)).injective
  change algebraMap F (curvePlaceCompletion v)
      ((curvePlaceRootsOfUnityEquiv hζ v).symm _ : Fˣ) =
    algebraMap F (curvePlaceCompletion v) (curvePlaceHilbertSymbol hζ v a b : Fˣ)
  rw [algebraMap_curvePlaceRootsOfUnityEquiv_symm_apply, algebraMap_curvePlaceHilbertSymbol]

/-- **Tame triviality on units.** At every place of a function field containing a primitive
`n`-th root of unity, the Hilbert symbol of degree `n` is trivial on pairs of local units. -/
theorem curvePlaceSteinbergSymbol_units (hζ : (primitiveRoots n F).Nonempty)
    (v : AlgebraicCurve.Place k F) {a b : (curvePlaceCompletion v)ˣ}
    (ha : a ∈ curvePlaceUnits v) (hb : b ∈ curvePlaceUnits v) :
    curvePlaceSteinbergSymbol hζ v a b = 1 := by
  have ht : tameSymbol (discreteLocalValuation (curvePlaceCompletion v)) a b = 1 :=
    tameSymbol_unitGroup_unitGroup
      (v := discreteLocalValuation (curvePlaceCompletion v)) ⟨a, ha⟩ ⟨b, hb⟩
  rw [show curvePlaceSteinbergSymbol hζ v a b =
      (curvePlaceRootsOfUnityEquiv hζ v).symm
        (hilbertNormResidue (primitiveRoots_curvePlaceCompletion_nonempty hζ v) a b) from rfl,
    hilbertNormResidue_tame (curvePlaceCompletionResidueField_natCast_ne_zero hζ v)
      (primitiveRoots_curvePlaceCompletion_nonempty hζ v) a b,
    ht, map_one, inv_one, map_one, map_one]

/-- **All Hilbert symbols are trivial on the local units**, stated for almost all places. -/
theorem eventually_curvePlaceSteinbergSymbol_units (hζ : (primitiveRoots n F).Nonempty) :
    ∀ᶠ v : AlgebraicCurve.Place k F in cofinite,
      ∀ u ∈ curvePlaceUnits v, ∀ u' ∈ curvePlaceUnits v,
        curvePlaceSteinbergSymbol hζ v u u' = 1 :=
  Eventually.of_forall fun v _ hu _ hu' => curvePlaceSteinbergSymbol_units hζ v hu hu'

/-- **Hilbert reciprocity as a product formula over all places** for the Steinberg symbols on
the completions of a function field. -/
theorem finprod_curvePlaceSteinbergSymbol (hζ : (primitiveRoots n F).Nonempty) (a b : Fˣ) :
    ∏ᶠ v : AlgebraicCurve.Place k F,
      curvePlaceSteinbergSymbol hζ v
        (Units.map (algebraMap F (curvePlaceCompletion v)).toMonoidHom a)
        (Units.map (algebraMap F (curvePlaceCompletion v)).toMonoidHom b) = 1 := by
  simpa only [curvePlaceSteinbergSymbol_algebraMap] using (functionFieldHilbertProduct hζ a b).2

end Langlands.KTheory

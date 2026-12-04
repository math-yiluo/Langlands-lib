import Langlands.Covering.KazhdanPatterson.AdelicTameLevels
import Langlands.Covering.BrylinskiDeligne.TorusK2Cover
import Langlands.KTheory.FunctionFieldHilbertSteinberg
import Langlands.Global.CurvePlaceAdeleDiagonal

/-! # The adelic Kazhdan–Patterson construction on actual curve completions -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Filter IsDedekindDomain Langlands.Global KTheory ValuativeRel
open scoped RestrictedProduct

attribute [local instance] trivialCoefficientAction

universe u

variable {k F : Type u} [Field k] [Field F] [Algebra k F] [Finite k]
  [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] [FunctionField k F]
  {n : ℕ} [NeZero n] (hζ : (primitiveRoots n F).Nonempty)

/-- The valuation subring of the completion at each place of the curve. -/
def kpCurveIntegralRings (v : AlgebraicCurve.Place k F) : Subring (curvePlaceCompletion v) :=
  (curvePlaceCompletionIntegers v).toSubring

/-- The Hilbert pairing of the Kazhdan–Patterson references on the actual
    completion, with values in the one global coefficient group. It is the
    inverse of the arithmetic pairing: the arithmetic Artin map of the second
    argument acts on an `n`-th root of the first. -/
def kpCurvePlacePairing (v : AlgebraicCurve.Place k F) : (curvePlaceCompletion v)ˣ →* (curvePlaceCompletion v)ˣ →* rootsOfUnity n F :=
  (curvePlaceSteinbergSymbol hζ v).toPairing⁻¹

/-- The source pairing is the arithmetic symbol with its arguments exchanged. -/
theorem kpCurvePlacePairing_apply (v : AlgebraicCurve.Place k F) (a b : (curvePlaceCompletion v)ˣ) :
    kpCurvePlacePairing hζ v a b = curvePlaceSteinbergSymbol hζ v b a := by
  rw [SteinbergSymbol.swap]
  rfl

private theorem mem_curvePlaceUnits_of_integral_unit (v : AlgebraicCurve.Place k F) (x : (curvePlaceCompletion v)ˣ)
    (hx : x ∈ (kpCurveIntegralRings v).toSubmonoid.units) : x ∈ curvePlaceUnits v := by
  let d : Valuation (curvePlaceCompletion v) (WithZero (Multiplicative ℤ)) := Valued.v
  have h₁ : d (x : curvePlaceCompletion v) ≤ 1 := hx.1
  have h₂ : d ((x⁻¹ : (curvePlaceCompletion v)ˣ) : curvePlaceCompletion v) ≤ 1 := hx.2
  rw [Units.val_inv_eq_inv_val, map_inv₀] at h₂
  have hp : 0 < d (x : curvePlaceCompletion v) := pos_iff_ne_zero.mpr ((map_ne_zero d).mpr x.ne_zero)
  exact (mem_curvePlaceUnits_iff x).mpr (le_antisymm h₁ ((inv_le_one₀ hp).mp h₂))

/-- In a function field containing the roots of unity the degree is tame at
    every place, so the local pairings are trivial on the integral units. -/
theorem kpCurvePlacePairing_integral_units (v : AlgebraicCurve.Place k F) (a : (curvePlaceCompletion v)ˣ) (ha : a ∈ (kpCurveIntegralRings v).toSubmonoid.units)
    (b : (curvePlaceCompletion v)ˣ) (hb : b ∈ (kpCurveIntegralRings v).toSubmonoid.units) : kpCurvePlacePairing hζ v a b = 1 := by
  rw [kpCurvePlacePairing_apply]
  exact curvePlaceSteinbergSymbol_units hζ v
    (mem_curvePlaceUnits_of_integral_unit v b hb) (mem_curvePlaceUnits_of_integral_unit v a ha)

/-- The determinant pairings on diagonal rational elements satisfy the
    product relation by the arithmetic reciprocity theorem. -/
theorem kpCurvePlacePairing_product (a b : Fˣ) :
    ∏ᶠ v : AlgebraicCurve.Place k F,
      kpCurvePlacePairing hζ v
        (Units.map (adeleDiagonalAt (kpCurveIntegralRings (k := k) (F := F)) (curvePlaceAdeleDiagonal k F) v).toMonoidHom a)
        (Units.map (adeleDiagonalAt (kpCurveIntegralRings (k := k) (F := F)) (curvePlaceAdeleDiagonal k F) v).toMonoidHom b) = 1 := by
  simp only [kpCurvePlacePairing_apply]
  exact finprod_curvePlaceSteinbergSymbol hζ b a

variable {r : ℕ} (c : ℤ)
  (hc : ∀ v : AlgebraicCurve.Place k F, (typeASteinbergProjection r (curvePlaceCompletion v)).ker ≤ Subgroup.center (TypeASteinbergGroup r (curvePlaceCompletion v)))
  (ρ : ∀ v : AlgebraicCurve.Place k F, (typeASteinbergProjection r (curvePlaceCompletion v)).ker →* rootsOfUnity n F)
  (s : ∀ v : AlgebraicCurve.Place k F, integralSpecialLinear (r + 1) (kpCurveIntegralRings v) →*
    (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : integralSpecialLinear (r + 1) (kpCurveIntegralRings v)), (s v x).right = x.val)

/-- The determinant-twisted restricted product on the actual curve
    completions, with the supplied special-linear lifts over the integral
    points. The levels are integral at every place. -/
def kpCurveAdelicCocycleData :
    RestrictedProductCocycleData (adelicTameLinearLevel (kpCurveIntegralRings (k := k) (F := F)) Set.univ r) (rootsOfUnity n F) :=
  steinbergAdelicKPCocycleData (kpCurveIntegralRings (k := k) (F := F)) Set.univ (fun _ _ => rfl) (kpCurvePlacePairing hζ)
    (fun v _ => kpCurvePlacePairing_integral_units hζ v) c hc ρ s hs

variable (hcoeff : ∀ v : AlgebraicCurve.Place k F, ∀ (α : TypeARoot (r + 1)) (a b : (curvePlaceCompletion v)ˣ),
    ρ v (typeASteinbergDefect α a b) = (kpCurvePlacePairing hζ v a b)⁻¹)
  (hTor : Function.Injective (typeATorusQuotientProjection r F))

include hζ in
private theorem degree_nonzero : (n : F) ≠ 0 :=
  (((mem_primitiveRoots (NeZero.pos n)).mp hζ.choose_spec).neZero').out

/-- Rational splitting over the actual adelic diagonal when the local
    pushouts use the Hilbert defects. The rational torus-quotient
    projection supplies the descent through the Steinberg kernel. -/
def kpCurveAdelicRationalLift : GeneralLinear r F →*
    (kpCurveAdelicCocycleData hζ c hc ρ s hs).cocycle.Extension :=
  steinbergAdelicKPRationalSplitting (kpCurveIntegralRings (k := k) (F := F)) (curvePlaceAdeleDiagonal k F) Set.univ
    (Eventually.of_forall fun _ => Set.mem_univ _)
    (fun _ _ => rfl) (kpCurvePlacePairing hζ)
    (fun v _ => kpCurvePlacePairing_integral_units hζ v) c hc ρ s hs n
    (degree_nonzero hζ) (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Fˣ)).mp a.property))
    hcoeff (kpCurvePlacePairing_product hζ) hTor

/-- The rational splitting projects to the diagonal in the restricted
    product of actual general linear groups. -/
theorem kpCurveAdelicRationalLift_right (g : GeneralLinear r F) :
    (kpCurveAdelicRationalLift hζ c hc ρ s hs hcoeff hTor g).right =
      adelicLinearDiagonal (kpCurveIntegralRings (k := k) (F := F)) (curvePlaceAdeleDiagonal k F)
        (eventually_le_adelicTameLinearLevel (kpCurveIntegralRings (k := k) (F := F)) Set.univ (Eventually.of_forall fun _ => Set.mem_univ _)) g :=
  rfl

end Langlands.KazhdanPatterson

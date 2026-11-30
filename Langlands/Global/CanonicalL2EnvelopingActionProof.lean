import Langlands.Global.CanonicalL2EnvelopingActionStatement
import Langlands.Global.CanonicalL2LieDerivativeProof
import Langlands.Automorphic.GroupSchemeFiniteVectorDifferential
import Langlands.Global.AdelicRightConvolutionEnveloping

/-! # Enveloping derivatives preserve canonical quotient representatives -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj ContDiff Manifold TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace Langlands.Global

open Langlands.Archimedean Langlands.Automorphic.GroupSchemeFunctions
  Langlands.Geometry.Manifold Langlands.GroupScheme
  AdelicGroupPoints InfiniteAdelicGroupPoints RestrictionSplitCentre

/-- The two complex enveloping actions preserve the canonical quotient representative
relation. -/
theorem canonicalL2EnvelopingAction : CanonicalL2EnvelopingActionStatement := by
  classical
  intro F _ _ G _ _ hG d hsmooth
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hsmooth
  let := smoothLieGroup F G hsmooth
  let H := InfiniteAdelicGroupPoints F G
  let I := 𝓘(ℝ, smoothModel F d)
  let : LieGroup I (minSmoothness ℝ 3) H := LieGroup.of_le (n := ∞) (by simp)
  dsimp only
  intro w f hInvariant hAE D
  let A := AdelicGroupPoints F G
  let Q := CanonicalQuotient F G
  let dq := canonicalMeasure F G
  let Γ := canonicalRationalSubgroup F G
  let R := (canonicalL2BoundedRightAction hG).comp (ofInfinite F G).toMonoidHom
  let V := Langlands.Archimedean.smoothVectors I R
  let S := FinitePlotSmoothRationalFunctions F G
  let Dv := SmoothVectorEnveloping.envelopingAction R
    (adelicDifferentialCommutator_of_smooth F G hsmooth)
  let Df := actualAdelicEnvelopingAction F G hsmooth
  let value (s : S) : A → ℂ := evaluate F G s.val
  let Represents (v : V) (s : S) : Prop :=
    IsLeftInvariantUnder F G Γ (value s) ∧
      ((v.val : Lp ℂ 2 dq) : Q → ℂ) =ᵐ[dq] fun q => value s q.out
  have hAdd (v v' : V) (s s' : S) (hv : Represents v s) (hv' : Represents v' s') :
      Represents (v + v') (s + s') := by
    constructor
    · intro a ha g
      change value s (a * g) + value s' (a * g) = value s g + value s' g
      rw [hv.1 a ha g, hv'.1 a ha g]
    · change ((v.val + v'.val : Lp ℂ 2 dq) : Q → ℂ) =ᵐ[dq]
        fun q => value s q.out + value s' q.out
      exact (Lp.coeFn_add v.val v'.val).trans (hv.2.add hv'.2)
  have hSmul (c : ℂ) (v : V) (s : S) (hv : Represents v s) :
      Represents (c • v) (c • s) := by
    constructor
    · intro a ha g
      change c • value s (a * g) = c • value s g
      rw [hv.1 a ha g]
    · change ((c • v.val : Lp ℂ 2 dq) : Q → ℂ) =ᵐ[dq] fun q => c • value s q.out
      exact (Lp.coeFn_smul c v.val).trans (hv.2.const_smul c)
  change Represents (Dv D w) (Df D f)
  induction D using complexEnveloping_induction with
  | h1 =>
    simpa only [map_one, Module.End.one_apply] using
      (show Represents w f from ⟨hInvariant, hAE⟩)
  | hadd D E hD hE =>
    simpa only [map_add, LinearMap.add_apply] using hAdd _ _ _ _ hD hE
  | hsmul c D hD =>
    simpa only [map_smul, LinearMap.smul_apply] using hSmul c _ _ hD
  | hgen X D hD =>
    let v : V := Dv D w
    let s : S := Df D f
    let gen := UniversalEnvelopingAlgebra.ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] X)
    let t : S := finitePlotSmoothDifferentialAction F G hsmooth X s
    have hv : Represents v s := hD
    simp only [map_mul, Module.End.mul_apply]
    change Represents (Dv gen v) (Df gen s)
    have hVector : (Dv gen v).val = lieDerivative I R X v.val := by
      simp only [Dv, gen, SmoothVectorEnveloping.envelopingAction_ι_tmul, one_smul]
      rfl
    have hFunction : Df gen s = t := by
      simp only [Df, gen, actualAdelicEnvelopingAction_generator]
      let Y : smoothModel F d := X
      change actualAdelicComplexDifferential F G hsmooth ((1 : ℂ) ⊗ₜ[ℝ] Y) s = t
      rw [actualAdelicComplexDifferential_tmul, one_smul]
    have hAt (g : A) : value t g =
        groupDirectionalValue I X (functionInfiniteSlice F G (value s) (finite F G g))
          (infinite F G g) := by
      conv_lhs => rw [← pair_projections F G g]
      exact evaluate_finitePlotSmoothDifferentialAction F G hsmooth X s
        (infinite F G g) (finite F G g)
    have hOrbit (g : A) : value t g =
        mvfderiv I (fun h => value s (g * ofInfinite F G h)) 1 X := by
      rw [hAt]
      have he (h : H) : g * ofInfinite F G h =
          pair F G (infinite F G g * h) (finite F G g) := by
        conv_lhs =>
          rw [← pair_projections F G g, pair_mul_right, infinite_ofInfinite, finite_ofInfinite, mul_one]
      unfold groupDirectionalValue functionInfiniteSlice
      simp only [he]
    rw [hFunction]
    constructor
    · intro a ha g
      have he : (fun h : H => value s ((a * g) * ofInfinite F G h)) =
          fun h => value s (g * ofInfinite F G h) := by
        funext h
        rw [mul_assoc, hv.1 a ha]
      rw [hOrbit, hOrbit, he]
    · change (((Dv gen v).val : Lp ℂ 2 dq) : Q → ℂ) =ᵐ[dq] fun q => value t q.out
      rw [hVector]
      have hSmooth (b : FiniteAdelicGroupPoints F G) :
          functionInfiniteSlice F G (value s) b ∈ InfinitePlotSmoothFunctions F G :=
        (finitePlotSmoothSlice F G b s).property
      exact (canonicalL2LieDerivative F G hG d hsmooth v.val (value s) v.property hv.1
        hSmooth hv.2 X).trans (ae_of_all _ fun q => (hAt q.out).symm)

end Langlands.Global

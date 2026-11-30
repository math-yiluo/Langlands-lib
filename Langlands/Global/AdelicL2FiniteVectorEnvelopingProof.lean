import Langlands.Global.AdelicL2FiniteVectorEnvelopingStatement
import Langlands.Global.AdelicCanonicalL2Smoothing
import Langlands.Global.AdelicRightConvolutionEnveloping
import Langlands.Automorphic.DifferentialInfiniteFiniteProof
import Langlands.Representation.Archimedean.ProductSmoothInfinitesimalCharacter

/-! # Stability under the canonical Hilbert enveloping action -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj ContDiff Manifold TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace Langlands.Global

open Langlands.Archimedean Langlands.Automorphic.GroupSchemeFunctions
  Langlands.Geometry.Manifold Langlands.GroupScheme Langlands.FiniteVectors
  AdelicGroupPoints InfiniteAdelicGroupPoints RestrictionSplitCentre

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Stability of the closed subspace, the compact orbit finiteness and the open finite
level under every enveloping derivative. -/
theorem adelicL2FiniteVectorEnveloping : AdelicL2FiniteVectorEnvelopingStatement := by
  classical
  intro F _ _ G _ _ hG d hsmooth K
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hsmooth
  let := smoothLieGroup F G hsmooth
  let M := InfiniteAdelicGroupPoints F G
  let I := 𝓘(ℝ, smoothModel F d)
  let : LieGroup I (minSmoothness ℝ 3) M := LieGroup.of_le (n := ∞) (by simp)
  dsimp only
  intro V hClosed hInvariant w hw hFin D
  let E := Lp ℂ 2 (canonicalMeasure F G)
  let full := canonicalL2BoundedRightAction hG
  let arch := (ofInfinite F G).toMonoidHom
  let R := full.comp arch
  let S := Langlands.Archimedean.smoothVectors I R
  let hcalc := adelicDifferentialCommutator_of_smooth F G hsmooth
  let action := SmoothVectorEnveloping.envelopingAction R hcalc
  change (action D w).val ∈ V ∧ IsCanonicalL2FiniteVector hG K (action D w).val
  have fixed (T : E →L[ℂ] E) (hT : ∀ a x, T (R a x) = R a (T x))
      (hx : T w.val = w.val) : T (action D w).val = (action D w).val := by
    have he : SmoothVectorEnveloping.smoothCommuting R T hT w = w := Subtype.ext hx
    simpa only [action, he] using SmoothVectorEnveloping.envelopingAction_comm R T hT hcalc D w
  let Kinf := K.comap arch
  let ρ : Representation ℂ Kinf S := (smoothRepresentation I R).comp Kinf.subtype
  let ρE : Representation ℂ Kinf E :=
    (ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp R).comp Kinf.subtype
  let j : ρ.IntertwiningMap ρE :=
    { toLinearMap := S.subtype
      isIntertwining' := fun g => by ext1 v; rfl }
  have hCompact : IsFiniteVector ρ w :=
    (isFiniteVector_map_iff j S.subtype_injective w).mp hFin.1
  let L := GroupLieAlgebra I M
  let : Module.Finite ℂ (ℂ ⊗[ℝ] L) := by
    change Module.Finite ℂ (ℂ ⊗[ℝ] smoothModel F d)
    infer_instance
  let deriv := SmoothVectorEnveloping.smoothLieAction R hcalc
  let complexDeriv := (Langlands.Algebra.ComplexLieExtension.lie deriv).toLinearMap
  have hReal (X : L) (v : S) :
      (complexDeriv ((1 : ℂ) ⊗ₜ[ℝ] X) v).val = lieDerivative I R X v.val := by
    change ((Langlands.Algebra.ComplexLieExtension.lie deriv ((1 : ℂ) ⊗ₜ[ℝ] X)) v).val = _
    rw [Langlands.Algebra.ComplexLieExtension.lie_tmul, one_smul]
    rfl
  have hGenerator (X : L) (v : S) (hv : IsFiniteVector ρ v) :
      IsFiniteVector ρ (action (UniversalEnvelopingAlgebra.ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] X)) v) := by
    have he : action (UniversalEnvelopingAlgebra.ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] X)) =
        complexDeriv ((1 : ℂ) ⊗ₜ[ℝ] X) :=
      Langlands.Algebra.ComplexLieExtension.enveloping_generator deriv _
    rw [he]
    apply isFiniteVector_bilinear_of_covariance ρ complexDeriv _ hv
    intro g
    refine ⟨(1 : ℂ) ⊗ₜ[ℝ] groupTangentConjugation I g.val X, Subtype.ext ?_⟩
    change R g.val (complexDeriv ((1 : ℂ) ⊗ₜ[ℝ] X) v).val =
      (complexDeriv ((1 : ℂ) ⊗ₜ[ℝ] groupTangentConjugation I g.val X) (ρ g v)).val
    rw [hReal, hReal]
    exact SmoothVectorEnveloping.apply_lieDerivative_eq R g.val X v.property
  have hCompactOut (D' : AdelicEnvelopingAlgebra F G hsmooth) :
      IsFiniteVector ρ (action D' w) := by
    induction D' using complexEnveloping_induction with
    | h1 => simpa only [map_one, Module.End.one_apply] using hCompact
    | hadd U W hU hW => simpa only [map_add, LinearMap.add_apply] using hU.add hW
    | hsmul c U hU => simpa only [map_smul, LinearMap.smul_apply] using hU.smul c
    | hgen X U hU =>
      simpa only [map_mul, Module.End.mul_apply] using hGenerator X _ hU
  refine ⟨?_, (hCompactOut D).map j, ?_⟩
  · let : CompleteSpace V := hClosed.completeSpace_coe
    have hP : ∀ a x, V.starProjection (R a x) = R a (V.starProjection x) :=
      fun a x => starProjection_canonicalL2RightAction hG V hInvariant (arch a) x
    exact Submodule.starProjection_eq_self_iff.mp
      (fixed V.starProjection hP (Submodule.starProjection_eq_self_iff.mpr hw))
  · obtain ⟨B, hBo, hB⟩ := hFin.2
    refine ⟨B, hBo, fun b hb => ?_⟩
    let T := full (ofFinite F G b)
    have hT : ∀ a x, T (R a x) = R a (T x) :=
      ProductSmoothVectors.finite_comm arch (ofFinite F G).toMonoidHom full
        (factors_commute F G) b
    exact fixed T hT (hB b hb)

end Langlands.Global

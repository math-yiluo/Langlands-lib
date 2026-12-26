import Langlands.Endoscopy.Weighted.SplittingFieldLift
import Langlands.Endoscopy.Weighted.SplittingFieldTower
import Langlands.Endoscopy.Weighted.ToralDescent
import Langlands.Endoscopy.Weighted.DiagramLieCoverTorus

/-! # Toral vectors after enlarging the splitting field -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.SplittingFieldLift

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

section Vector

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (φ : SeparableClosure F ≃ₐ[F] K) (P : GaloisPinningData F K G)

local notation "Ω" => SeparableClosure F

/-- The toral values of a point over `K`, moved to the separable closure
through `φ`. -/
def sepValues (U : ToralPoint (LocalDuality.pinningDatum P) K) :
    ToralPoint (LocalDuality.pinningDatum P) Ω :=
  φ.symm.toAlgHom.toRingHom.toAddMonoidHom.toIntLinearMap.comp U

theorem sepValues_apply (U : ToralPoint (LocalDuality.pinningDatum P) K)
    (χ : (LocalDuality.pinningDatum P).X) : sepValues φ P U χ = φ.symm (U χ) :=
  rfl

theorem sepPin_torus : (sepPin φ P).torus = P.torus :=
  rfl

theorem sepPin_inclusion : (sepPin φ P).inclusion = P.inclusion :=
  rfl

/-- The rational-structure vector of a toral point is the torus inclusion
applied to its tangent vector. -/
theorem vec_toMul (U : ToralPoint (LocalDuality.pinningDatum P) K) :
    (DiagramLieCoverTorus.vec P U).toMul =
      Lie.targetMap P.inclusion K
        (Lie.kernelBaseChangeEquiv F K P.torus.toGrp K (DiagramLieCoverTorus.tangent P U)) :=
  Lie.kernelBaseChangeEquiv_target P.inclusion (DiagramLieCoverTorus.tangent P U)

variable [IsAffineHom P.torus.toGrp.X.hom]

/-- The tangent vector of a toral point over `K`, moved to the separable
closure, is the realization of its moved toral values. -/
theorem lift_sep (U : ToralPoint (LocalDuality.pinningDatum P) K) :
    lieKernelMap P.torus.toGrp φ.symm.toAlgHom
        (Lie.kernelBaseChangeEquiv F K P.torus.toGrp K (DiagramLieCoverTorus.tangent P U)) =
      (toralCoordinate.lift (T := P.torus) (sepPin φ P).isSplitTorus (sepDatum φ P).weightEquiv
        (sepValues φ P U)).toMul := by
  let := fieldAlgebra φ
  have := fieldTower φ
  apply toralCoordinate.ext F Ω P.torus (sepPin φ P).isSplitTorus
  intro ψ
  obtain ⟨χ, rfl⟩ := (sepDatum φ P).weightEquiv.surjective ψ
  let t := Lie.kernelBaseChangeEquiv F K P.torus.toGrp K (DiagramLieCoverTorus.tangent P U)
  have h := toralCoordinate_tower F K Ω P.torus χ t
  have e1 : lieKernelMap P.torus.toGrp (IsScalarTower.toAlgHom F K Ω) t =
      lieKernelMap P.torus.toGrp φ.symm.toAlgHom t :=
    congrArg (fun a : K →ₐ[F] Ω => lieKernelMap P.torus.toGrp a t) (AlgHom.ext fun _ => rfl)
  have e2 : StarActionFiniteStage.towerCharacterOf (algebraBaseMap F K) (algebraBaseMap K Ω) P.torus
      (algebraBaseMap F Ω) (algebraBaseMap_comp_algebraBaseMap F K Ω) χ =
      (sepDatum φ P).weightEquiv χ := rfl
  have e3 := toralCoordinate.lift_apply (T := P.torus)
    (sepPin φ P).isSplitTorus (sepDatum φ P).weightEquiv (sepValues φ P U) χ
  rw [e1, e2] at h
  refine (h.trans ?_).trans e3.symm
  exact congrArg φ.symm ((congrArg
    (fun t' : lieKernel P.toSplitPinning.torus.toGrp K => StableToralClassProof.coord t' χ)
    ((Lie.kernelBaseChangeEquiv F K P.torus.toGrp K).symm_apply_apply
      (DiagramLieCoverTorus.tangent P U))).trans (DiagramLieCoverTorus.coord_tangent P U χ))

/-- **Vectors over the separable closure.** Moving the rational-structure
vector of a toral point over `K` to the separable closure gives the chart
vector of the moved toral values, in the characters of the lifted pinning. -/
theorem vec_sep (U : ToralPoint (LocalDuality.pinningDatum P) K) :
    lieKernelMapLinear G φ.symm.toAlgHom (DiagramLieCoverTorus.vec P U) =
      toralCoordinate.chartVector (T := P.torus) P.inclusion (sepPin φ P).isSplitTorus
        (sepDatum φ P).weightEquiv (sepValues φ P U) := by
  apply Additive.toMul.injective
  change lieKernelMap G φ.symm.toAlgHom (DiagramLieCoverTorus.vec P U).toMul =
    Lie.targetMap P.inclusion Ω (toralCoordinate.lift (T := P.torus) (sepPin φ P).isSplitTorus
        (sepDatum φ P).weightEquiv (sepValues φ P U)).toMul
  rw [vec_toMul, lieKernelMap_target]
  exact congrArg (Lie.targetMap P.inclusion Ω) (lift_sep φ P U)

end Vector

end Langlands.Endoscopy.Weighted.SplittingFieldLift

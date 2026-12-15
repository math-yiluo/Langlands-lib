import Langlands.Representation.RealReductive.CompactGradingNormalizer
import Langlands.Representation.RealReductive.GradedLeviProjection
import Langlands.Representation.RealReductive.ExteriorCartanInvolution

/-! # Theta-stable parabolics from compact gradings -/

noncomputable section
set_option autoImplicit false
open scoped TensorProduct

namespace Langlands.RealReductive

open RealGrading
open private compactAdjointEigenspace from Langlands.Representation.RealReductive.Vogan.ThetaParabolic

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] (R : RealReductiveGroup A G) (Z : R.realKAlgebra)

namespace RealReductiveGroup

local notation "T" => (Complex.I ⊗ₜ[ℝ] (Z : R.lieAlgebra))
local notation "N" => R.complexLieNormalizer (R.compactGradingParabolic Z)
local notation "D" => LieAlgebra.ad ℂ R.complexLieAlgebra (T)

private theorem gradedEigenspace (c : ℝ) : compactAdjointEigenspace R Z c =
    Module.End.eigenspace (D) (c : ℂ) := by
  ext X
  rw [compactAdjointEigenspace, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero,
    LinearMap.smul_apply, LinearMap.id_apply, Module.End.mem_eigenspace_iff]

theorem compactGrading_thetaStable :
    (R.compactGradingParabolic Z).toSubmodule.map (R.lieCartan.baseChange ℂ) =
      (R.compactGradingParabolic Z).toSubmodule := by
  have he : R.complexLieCartan (T) = T := by
    rw [R.complexLieCartan_tmul, R.mem_realKAlgebra_iff_lieCartan.mp Z.property]
  have hm (X : R.complexLieAlgebra) := map_mem_nonnegativeLie_iff (T) R.complexLieCartan he X
  ext X
  constructor
  · rintro ⟨Y, hy, rfl⟩
    exact (hm Y).mpr hy
  · intro hx
    exact ⟨R.complexLieCartan X, (hm X).mpr hx, R.complexLieCartan_involutive X⟩

private def gradingLeviAux (S : Subgroup G) (e : S = R.compactGeneratorCentralizer Z) :
    RealReductiveSubgroup R S := e.symm ▸ R.compactGeneratorCentralizerSubgroup Z

private theorem gradingLeviAux_range (S : Subgroup G) (e : S = R.compactGeneratorCentralizer Z) :
    LinearMap.range (R.gradingLeviAux Z S e).complexInclusion.toLinearMap = LinearMap.ker (D) := by
  subst S
  change LinearMap.range (R.compactGeneratorCentralizerSubgroup Z).complexInclusion.toLinearMap = _
  rw [Langlands.RealReductive.compactGeneratorCentralizer A G R Z]
  have he : T = Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] (Z : R.lieAlgebra)) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  ext X
  rw [he, map_smul, LinearMap.mem_ker, LinearMap.mem_ker, LinearMap.smul_apply,
    smul_eq_zero, or_iff_right Complex.I_ne_zero]

variable (hR : R.IsInnerType) (hspan : (⨆ c : ℝ, Module.End.eigenspace
    (LieAlgebra.ad ℂ R.complexLieAlgebra (Complex.I ⊗ₜ[ℝ] (Z : R.lieAlgebra))) (c : ℂ)) = ⊤)

/-- The compact generator centralizer, realized on the real normalizer. -/
def compactGradingLevi := R.gradingLeviAux Z (N) (R.compactGrading_normalizer_eq Z hR hspan)

local notation "Lev" => R.compactGradingLevi Z hR hspan

theorem compactGradingLevi_range :
    LinearMap.range (Lev).complexInclusion.toLinearMap = LinearMap.ker (D) :=
  R.gradingLeviAux_range Z _ _

private theorem gradingLevi_injective : Function.Injective (Lev).complexInclusion :=
  Module.Flat.lTensor_preserves_injective_linearMap (M := ℂ) (Lev).lieInclusion.toLinearMap
    (fun _ _ h => Subtype.ext (congrArg (fun W : R.lieAlgebra => (W : A)) h))

/-- Construct a theta-stable parabolic from a compact generator whose imaginary
multiple acts with a spanning family of eigenspaces of real eigenvalues. -/
def thetaParabolicOfGrading : VoganThetaParabolic R where
  lie := R.compactGradingParabolic Z
  thetaStable := R.compactGrading_thetaStable Z
  levi := Lev
  leviInLie := mem_nonnegativeLie_of_range (T) (Lev).complexInclusion
    (R.compactGradingLevi_range Z hR hspan)
  projection := leviProjection (T) (Lev).complexInclusion (R.gradingLevi_injective Z hR hspan)
    (R.compactGradingLevi_range Z hR hspan)
  projectionOnLevi := leviProjection_inclusion (T) (Lev).complexInclusion
    (R.gradingLevi_injective Z hR hspan) (R.compactGradingLevi_range Z hR hspan)
  projectionAd k X := by
    refine leviProjection_equivariant (T) (Lev).complexInclusion (R.gradingLevi_injective Z hR hspan)
      (R.compactGradingLevi_range Z hR hspan) (R.complexAdjoint (k.1 : G))
      (R.compactGrading_fixed Z hR hspan k.1) ((Lev).group.pairAdjoint k) ?_ X
    intro Y
    rw [(Lev).map_pairAdjoint, VoganThetaParabolic.pairAdjoint_eq_complexAdjoint]
    rfl
  compactGrading := by
    refine ⟨Z, ?_, ?_, ?_⟩
    · simpa only [R.gradedEigenspace] using hspan
    · rw [R.gradedEigenspace, Complex.ofReal_zero, Module.End.eigenspace_zero]
      exact R.compactGradingLevi_range Z hR hspan
    · simp only [R.gradedEigenspace]
      exact leviProjection_ker (T) (Lev).complexInclusion (R.gradingLevi_injective Z hR hspan)
        (R.compactGradingLevi_range Z hR hspan)

theorem thetaParabolicOfGrading_levi :
    LinearMap.range (R.thetaParabolicOfGrading Z hR hspan).levi.complexInclusion.toLinearMap =
      LinearMap.ker (D) := R.compactGradingLevi_range Z hR hspan

theorem thetaParabolicOfGrading_nilradical :
    (R.thetaParabolicOfGrading Z hR hspan).ambientNilradical = positivePart (T) :=
  leviProjection_ker (T) (Lev).complexInclusion (R.gradingLevi_injective Z hR hspan)
    (R.compactGradingLevi_range Z hR hspan)

end RealReductiveGroup
end Langlands.RealReductive

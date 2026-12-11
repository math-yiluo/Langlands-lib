import Langlands.Representation.Archimedean.ParabolicRootDecomposition
import Langlands.Representation.RealReductive.IwasawaCoordinatesExist
import Langlands.Representation.RealReductive.IwasawaPositiveRootBasis
import Langlands.Representation.RealReductive.ParabolicNilradicalTrace
import Langlands.Representation.RealReductive.ParabolicRootTrace
import Langlands.Representation.RealReductive.SphericalFunctionProduct

/-! # Iwasawa coordinates of a specified minimal pair -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.ParabolicPair

open private nilpotentAd from Langlands.Representation.RealReductive.SphericalFunction
open private realNilradical realNilradicalEquiv from
  Langlands.Representation.RealReductive.ParabolicNilradicalTrace

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

/-- Iwasawa coordinates using the positive system of the minimal pair. -/
def minimalIwasawaCoordinates (hP : P.IsMinimal) : R.IwasawaCoordinates :=
  R.iwasawaCoordinatesOf P.splitLieSubalgebra
    (P.isMaximalAbelianSubspace_splitLieSubalgebra
      (fun X hX hc => hP (X : 𝔸) X.property hX (fun H hH => (hc H hH).symm))) P.splitRegular
    P.isRestrictedRegular_splitRegular

/-- The two realizations of the split component use the same ambient algebra element. -/
def minimalIwasawaSplitEquiv (hP : P.IsMinimal) :
    P.splitPart ≃ₗ[ℝ] (P.minimalIwasawaCoordinates hP).split where
  toFun X := ⟨P.splitLieInclusion X, X.property⟩
  invFun Y := ⟨(Y : R.lieAlgebra), Y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem minimalIwasawa_rho (hP : P.IsMinimal) (H : P.splitPart) :
    (P.minimalIwasawaCoordinates hP).rho (P.minimalIwasawaSplitEquiv hP H) = P.rho H := by
  let d := P.minimalIwasawaCoordinates hP
  let N := R.iwasawaNilpotentSpace (d.direction : R.lieAlgebra)
  let X := P.minimalIwasawaSplitEquiv hP H
  let e : N ≃ₗ[ℝ] P.nilradical :=
    (LinearEquiv.ofEq _ _ P.nilradical_comap_eq_iwasawaNilpotentSpace.symm).trans
      (realNilradicalEquiv P)
  have he : e.conj (nilpotentAd d X) = P.nilradicalSplitAd H := by
    ext1 Y
    apply Subtype.ext
    rfl
  change (2 : ℝ)⁻¹ * LinearMap.trace ℝ N (nilpotentAd d X) = _
  rw [← LinearMap.trace_conj' (nilpotentAd d X) e, he, P.trace_nilradicalAd]
  ring

theorem minimalIwasawa_root_of_eigenvector (hP : P.IsMinimal)
    {α : Module.Dual ℝ (P.minimalIwasawaCoordinates hP).split} (hα : 0 < α
      (P.minimalIwasawaCoordinates hP).direction)
    {Y : R.lieAlgebra} (hY : Y ≠ 0)
    (hEig : ∀ X : (P.minimalIwasawaCoordinates hP).split,
      ⁅(X : R.lieAlgebra), Y⁆ = α X • Y) :
    α.comp (P.minimalIwasawaSplitEquiv hP).toLinearMap ∈ P.positiveRoots := by
  let β := α.comp (P.minimalIwasawaSplitEquiv hP).toLinearMap
  have hβ : 0 < β P.regularElement := hα
  have hy : (Y : 𝔸) ∈ P.rootSpace β :=
    P.mem_rootSpace.mpr ⟨Y.property, fun X =>
      congrArg Subtype.val (hEig (P.minimalIwasawaSplitEquiv hP X))⟩
  refine ⟨⟨fun hz => hβ.ne' (LinearMap.congr_fun hz _), ?_⟩, hβ⟩
  intro hz
  exact hY (Subtype.ext ((Submodule.mem_bot ℝ).mp (hz ▸ hy)))

end Langlands.RealReductive.ParabolicPair

namespace Langlands.RealReductive

open Langlands.LinearLieGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- The ordinary trace form as a linear functional in its second variable. -/
def traceFormLinearRight (a : 𝔸) : 𝔸 →ₗ[ℝ] ℝ :=
  (LinearMap.trace ℝ 𝔸).comp ((Algebra.lmul ℝ 𝔸).toLinearMap.comp (LinearMap.mulLeft ℝ a))

theorem traceFormLinearRight_apply (a X : 𝔸) : traceFormLinearRight a X = traceForm a X :=
  rfl

namespace RealReductiveGroup.IwasawaCoordinates

variable (d : R.IwasawaCoordinates)

/-- The exponential Iwasawa weight with a trace-dual inducing parameter. -/
def parameterWeight (a : 𝔸) (g : G) : ℝ :=
  Real.exp (d.rho (d.projection g) + traceForm a (((d.projection g : d.split) : R.lieAlgebra) : 𝔸))

theorem continuous_parameterWeight (a : 𝔸) : Continuous (d.parameterWeight a) := by
  let ℓ := d.rho + (traceFormLinearRight a).comp
    (R.lieAlgebra.subtype.comp d.split.toSubmodule.subtype)
  exact (ℓ.continuous_of_finiteDimensional.comp d.continuous_projection).rexp

end RealReductiveGroup.IwasawaCoordinates

end Langlands.RealReductive

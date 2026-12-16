import Langlands.Representation.RealReductive.VoganRealKernel
import Langlands.Representation.RealReductive.VoganKernelCharacter

/-! # Normalized real parabolic coefficients and scalar directions -/

noncomputable section
namespace Langlands.RealReductive.ParabolicPair
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair RealReductiveGroup
open Langlands.Automorphic
open private isGKModule_restrict from
  Langlands.Representation.RealReductive.InfinitesimalCharacterFiniteLengthReductionProof
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w z
variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

local notation "N" => P.zeroProjectionLie.ker
local notation "D" => P.realSplitInduction

private theorem parabolic_adjoint_gk :
    P.realParabolicPair.IsGKModule P.realParabolicAdjoint (LieAlgebra.ad ℂ P.complexParabolicLie) := by
  refine ⟨fun X => ?_,fun X l => ?_,fun γ Y h X l => ?_,fun k Y X => ?_⟩
  · change Module.Finite ℂ (Langlands.FiniteVectors.orbitSpan P.realParabolicAdjoint X)
    infer_instance
  · obtain ⟨φ,hφ⟩ := LinearMap.exists_extend (p := P.complexParabolicLie.toSubmodule) l
    rw [← hφ]
    exact (R.continuous_apply_complexAdjoint φ (X : R.complexLieAlgebra)).comp
      (continuous_subtype_val.comp P.zeroLeviCompactMap_continuous)
  · obtain ⟨φ,hφ⟩ := LinearMap.exists_extend (p := P.complexParabolicLie.toSubmodule) l
    rw [← hφ]
    have ht := P.realParabolicZuckermanMap_isGeometric.2 _ _
      (P.realParabolicCoinductionMap_isGeometric.2 γ Y h)
    exact R.harishChandraPair_isCompatible.hasDerivAt_ad _ _ ht X φ
  · exact P.realParabolicPair.ad_lie k Y X

private theorem kernel_adjoint_stable : PlaceComponent.IsStable P.realParabolicAdjoint
    (LieAlgebra.ad ℂ P.complexParabolicLie) (N).toSubmodule := by
  constructor
  · intro k X hX
    apply LieHom.mem_ker.mpr
    rw [P.zeroProjectionLie_ad, LieHom.mem_ker.mp hX, map_zero]
  · intro Y X hX
    apply LieHom.mem_ker.mpr
    change P.zeroProjectionLie ⁅Y,X⁆ = 0
    rw [LieHom.map_lie, LieHom.mem_ker.mp hX, lie_zero]

/-- The kernel of the projection, with the parabolic adjoint action. -/
def kernelAdjoint : ModuleRep.{v,u,u} P.realParabolicPair where
  Space := (N).toSubmodule
  groupAction := PlaceComponent.restrictCompact P.kernel_adjoint_stable
  lieAction := PlaceComponent.restrictLie P.kernel_adjoint_stable
  isGKModule := isGKModule_restrict P.realParabolicPair P.kernel_adjoint_stable P.parabolic_adjoint_gk

variable (ν : P.ComplexDual)

/-- The normalized scalar character on the kernel. -/
def kernelWeight : Module.Dual ℂ (N) := (P.normalizedShift ν).comp (N).incl.toLinearMap

/-- Invariant scalar directions for the normalized coefficient. -/
def kernelDirections : ScalarDirections P.kernelAdjoint where
  dir := (N).incl.toLinearMap
  weight := P.kernelWeight ν
  group _ _ := rfl
  bracket _ _ := rfl
  fixed k X := P.normalizedShift_ad ν k ((N).incl X)
  killed Y X := P.normalizedShift_lie ν Y ((N).incl X)

theorem coefficient_kernelWeight (W : ModuleRep.{v,u,z} P.zeroLevi.harishChandraPair) :
    (D).HasKernelCharacter (P.kernelWeight ν) (P.realParabolicCoefficient W ν) := by
  intro Z x
  change P.realParabolicCoefficientLie W ν Z.val x = P.normalizedShift ν Z.val • x
  rw [P.realParabolicCoefficientLie_eq, LieHom.mem_ker.mp Z.prop, map_zero, LinearMap.zero_apply,
    zero_add]

theorem coefficient_section (W : ModuleRep.{v,u,z} P.zeroLevi.harishChandraPair) :
    ((D).onSection (P.realParabolicCoefficient W ν)).IsEquivalent W := by
  refine ⟨LinearEquiv.refl ℂ W.Space, fun _ _ => rfl, ?_⟩
  intro Y x
  change P.realParabolicCoefficientLie W ν (P.complexParabolicZeroLeviInclusion Y) x = W.lieAction Y x
  rw [P.realParabolicCoefficientLie_eq, P.zeroProjectionLie_inclusion, P.normalizedShift_inclusion,
    zero_smul, add_zero]

variable {K : Type v} [Group K] [TopologicalSpace K] {L : Type u} [LieRing L] [LieAlgebra ℂ L]
  {B : HarishChandraPair K L} (i : B.RelativePairHom P.zeroLevi.harishChandraPair)
  (hi : i.IsGeometric) (h₁ : ∀ γ x, B.IsTangent γ x → γ 0 = 1)

/-- Derived coinduction to a normalized parabolic coefficient is tested on the
zero Levi when the input has the prescribed scalar action. -/
theorem derived_coefficient_iff {X : ModuleRep.{v,u,max u v w} ((D).pullPair i)}
    {W : ModuleRep.{v,u,z} P.zeroLevi.harishChandraPair} {n : ℕ}
    (hx : ((D).pull i hi h₁).HasKernelCharacter (P.kernelWeight ν) X) :
    IsDerivedRightAdjointValue ((D).pullMap i) n X (P.realParabolicCoefficient W ν) ↔
      IsDerivedRightAdjointValue i n (((D).pull i hi h₁).onSection X) W := by
  rw [SplitPairInduction.derived_pull_iff.{v,u,w,z} (D) i hi h₁ (P.kernelDirections ν)
    (LinearEquiv.refl ℂ (N)) (fun _ => rfl) (fun _ => rfl) hx (P.coefficient_kernelWeight ν W)]
  exact ⟨fun h => h.of_equivalent (P.coefficient_section ν W),
    fun h => h.of_equivalent (P.coefficient_section ν W).symm⟩

end Langlands.RealReductive.ParabolicPair

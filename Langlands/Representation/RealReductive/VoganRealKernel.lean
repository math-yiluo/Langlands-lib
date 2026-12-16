import Langlands.Representation.RealReductive.VoganRealProjection
import Langlands.Representation.RealReductive.VoganSplitPairInduction
import Langlands.Representation.RealReductive.CompactEnvelopingInductionCompatibleProof
import Langlands.Representation.RealReductive.InfinitesimalCharacterFiniteLengthReductionProof
import Langlands.Algebra.EnvelopingMapInjective

/-! # The regular enveloping module of the kernel of the zero Levi projection -/

noncomputable section
namespace Langlands.RealReductive.ParabolicPair
open Langlands.Archimedean.HarishChandraPair RealReductiveGroup Langlands.FiniteVectors
open Langlands.Archimedean.InfinitesimalCharacter (envInduction)
open UniversalEnvelopingAlgebra Langlands.Automorphic
open private adjointOrbitProperties from
  Langlands.Representation.RealReductive.CompactEnvelopingInductionCompatibleProof
open private isGKModule_restrict from
  Langlands.Representation.RealReductive.InfinitesimalCharacterFiniteLengthReductionProof

attribute [local instance 100] LieRing.ofAssociativeRing
universe u v
variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

local notation "U" => UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra
local notation "N" => P.zeroProjectionLie.ker
local notation "A" => UniversalEnvelopingAlgebra ℂ (N)

private def twoSided {L B : Type*} [LieRing L] [LieAlgebra ℂ L] [Ring B] [Algebra ℂ B]
    (f g : L →ₗ⁅ℂ⁆ B) : L →ₗ⁅ℂ⁆ Module.End ℂ B where
  toFun X := LinearMap.mulLeft ℂ (f X) - LinearMap.mulRight ℂ (g X)
  map_add' X Y := by
    ext1 a
    change f (X+Y) * a - a * g (X+Y) = (f X * a - a * g X) + (f Y * a - a * g Y)
    rw [map_add, map_add, add_mul, mul_add]
    abel
  map_smul' c X := by
    ext1 a
    change f (c • X) * a - a * g (c • X) = c • (f X * a - a * g X)
    rw [map_smul, map_smul, smul_mul_assoc, mul_smul_comm, smul_sub]
  map_lie' {X Y} := by
    ext1 a
    change f ⁅X,Y⁆ * a - a * g ⁅X,Y⁆ =
      (f X * (f Y * a - a * g Y) - (f Y * a - a * g Y) * g X) -
      (f Y * (f X * a - a * g X) - (f X * a - a * g X) * g Y)
    simp only [LieHom.map_lie, LieRing.of_associative_ring_bracket, mul_sub, sub_mul, mul_assoc]
    abel

private def retractLie : P.complexParabolicLie →ₗ⁅ℂ⁆ P.complexParabolicLie :=
  P.complexParabolicZeroLeviInclusion.comp P.zeroProjectionLie

private def generator : P.complexParabolicLie →ₗ⁅ℂ⁆ U :=
  (ι ℂ).comp P.complexParabolicLie.incl

private def kernelRegularLie : P.complexParabolicLie →ₗ⁅ℂ⁆ Module.End ℂ (U) :=
  twoSided P.generator (P.generator.comp P.retractLie)

private theorem kernelRegularLie_apply (X : P.complexParabolicLie) (a : U) :
    P.kernelRegularLie X a = P.generator X * a - a * P.generator (P.retractLie X) := rfl

private def kernelCompact : Representation ℂ P.zeroLevi.maximalCompact (U) :=
  (CompactEnvelopingInduction.adjointRepresentation R).comp P.zeroLeviCompactMap

private theorem compact_generator (k : P.zeroLevi.maximalCompact) (X : P.complexParabolicLie) :
    R.envelopingAdjoint (P.zeroLeviCompactMap k : G) (P.generator X) =
      P.generator (P.realParabolicAdjoint k X) := by
  change R.envelopingAdjoint _ (ι ℂ (X : R.complexLieAlgebra)) = _
  rw [envelopingAdjoint_ι, ← pairAdjoint_eq_complexAdjoint]
  rfl

private theorem retract_inclusion (X : P.zeroLevi.complexLieAlgebra) :
    P.retractLie (P.complexParabolicZeroLeviInclusion X) = P.complexParabolicZeroLeviInclusion X := by
  rw [retractLie, LieHom.comp_apply, P.zeroProjectionLie_inclusion]

private theorem retract_ad (k : P.zeroLevi.maximalCompact) (X : P.complexParabolicLie) :
    P.retractLie (P.realParabolicAdjoint k X) = P.realParabolicAdjoint k (P.retractLie X) := by
  simp only [retractLie, LieHom.comp_apply, P.zeroProjectionLie_ad, P.realParabolicAdjoint_zeroLeviInclusion]

private theorem kernel_gk : P.realParabolicPair.IsGKModule P.kernelCompact P.kernelRegularLie := by
  refine ⟨fun a => ?_, fun a l => ?_, fun γ X h a l => ?_, fun k X a => ?_⟩
  · let ρ := CompactEnvelopingInduction.adjointRepresentation R
    have : FiniteDimensional ℂ (orbitSpan ρ a) := (adjointOrbitProperties R a).1
    apply Submodule.finiteDimensional_of_le (S₂ := orbitSpan ρ a)
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k,rfl⟩
    exact action_mem_orbitSpan ρ (P.zeroLeviCompactMap k) a
  · exact ((adjointOrbitProperties R a).2.1 l).comp P.zeroLeviCompactMap_continuous
  · have ht := P.realParabolicZuckermanMap_isGeometric.2 _ _
      (P.realParabolicCoinductionMap_isGeometric.2 γ X h)
    obtain ⟨Y, _, rfl⟩ := h
    rw [P.kernelRegularLie_apply, P.retract_inclusion]
    exact (adjointOrbitProperties R a).2.2 _ _ ht l
  · change R.envelopingAdjoint (P.zeroLeviCompactMap k : G) (P.kernelRegularLie X a) =
      P.kernelRegularLie (P.realParabolicAdjoint k X) (R.envelopingAdjoint (P.zeroLeviCompactMap k : G) a)
    rw [P.kernelRegularLie_apply, P.kernelRegularLie_apply, map_sub, map_mul, map_mul,
      P.compact_generator, P.compact_generator, P.retract_ad]

/-- Embedding of the kernel enveloping algebra into the ambient enveloping algebra. -/
def kernelEnveloping : (A) →ₐ[ℂ] U :=
  lift ℂ (P.generator.comp (N).incl)

theorem kernelEnveloping_injective : Function.Injective P.kernelEnveloping :=
  Langlands.Algebra.UniversalEnveloping.lift_comp_injective
    (P.complexParabolicLie.incl.comp (N).incl)
    (fun _ _ h => Subtype.ext (Subtype.ext h))

private theorem kernelEnveloping_generator (Z : N) :
    P.kernelEnveloping (ι ℂ Z) = P.generator Z.val := by
  rw [kernelEnveloping, lift_ι_apply]
  rfl

private theorem generator_mem {X : P.complexParabolicLie} (h : P.zeroProjectionLie X = 0) :
    P.generator X ∈ P.kernelEnveloping.range :=
  ⟨ι ℂ (⟨X, LieHom.mem_ker.mpr h⟩ : N), P.kernelEnveloping_generator _⟩

private theorem kernel_compact_mem (k : P.zeroLevi.maximalCompact) (a : A) :
    R.envelopingAdjoint (P.zeroLeviCompactMap k : G) (P.kernelEnveloping a) ∈
      P.kernelEnveloping.range := by
  induction a using envInduction with
  | algebraMap c => rw [AlgHom.commutes, (R.envelopingAdjoint (P.zeroLeviCompactMap k : G)).commutes]; exact Subalgebra.algebraMap_mem _ _
  | ι Z =>
    rw [P.kernelEnveloping_generator, P.compact_generator]
    apply P.generator_mem
    rw [P.zeroProjectionLie_ad, LieHom.mem_ker.mp Z.prop, map_zero]
  | add a b ha hb => rw [map_add, map_add]; exact Subalgebra.add_mem _ ha hb
  | mul a b ha hb => rw [map_mul, map_mul]; exact Subalgebra.mul_mem _ ha hb

private theorem kernel_commutator_mem (X : P.complexParabolicLie) (a : A) :
    P.generator X * P.kernelEnveloping a - P.kernelEnveloping a * P.generator X ∈
      P.kernelEnveloping.range := by
  induction a using envInduction with
  | algebraMap c =>
    rw [AlgHom.commutes, Algebra.commutes, sub_self]
    exact Subalgebra.zero_mem _
  | ι Z =>
    rw [P.kernelEnveloping_generator, ← LieRing.of_associative_ring_bracket, ← LieHom.map_lie]
    apply P.generator_mem
    rw [LieHom.map_lie, LieHom.mem_ker.mp Z.prop, lie_zero]
  | add a b ha hb =>
    rw [map_add, mul_add, add_mul, add_sub_add_comm]
    exact Subalgebra.add_mem _ ha hb
  | mul a b ha hb =>
    have h (x : A) : P.kernelEnveloping x ∈ P.kernelEnveloping.range := ⟨x,rfl⟩
    rw [map_mul]
    convert P.kernelEnveloping.range.add_mem (P.kernelEnveloping.range.mul_mem ha (h b))
      (P.kernelEnveloping.range.mul_mem (h a) hb) using 1
    simp only [mul_sub, sub_mul, mul_assoc]
    abel

private theorem kernel_stable : PlaceComponent.IsStable P.kernelCompact P.kernelRegularLie
    P.kernelEnveloping.range.toSubmodule := by
  constructor
  · rintro k _ ⟨a,rfl⟩
    exact P.kernel_compact_mem k a
  · rintro X _ ⟨a,rfl⟩
    have hX : P.zeroProjectionLie (X - P.retractLie X) = 0 := by
      rw [map_sub, retractLie, LieHom.comp_apply, P.zeroProjectionLie_inclusion, sub_self]
    change P.kernelRegularLie X (P.kernelEnveloping a) ∈ P.kernelEnveloping.range
    rw [P.kernelRegularLie_apply]
    convert P.kernelEnveloping.range.add_mem
      (P.kernelEnveloping.range.mul_mem (P.generator_mem hX) (show
        P.kernelEnveloping a ∈ P.kernelEnveloping.range from ⟨a,rfl⟩))
      (P.kernel_commutator_mem (P.retractLie X) a) using 1
    rw [map_sub, sub_mul]
    abel

/-- The parabolic module generated by the unit in the kernel enveloping algebra. -/
def kernelRegular : ModuleRep.{v,u,u} P.realParabolicPair where
  Space := P.kernelEnveloping.range.toSubmodule
  groupAction := PlaceComponent.restrictCompact P.kernel_stable
  lieAction := PlaceComponent.restrictLie P.kernel_stable
  isGKModule := isGKModule_restrict P.realParabolicPair P.kernel_stable P.kernel_gk

/-- Coordinates given by the enveloping algebra of the kernel. -/
def kernelCoord : (A) ≃ₗ[ℂ] P.kernelRegular.Space :=
  LinearEquiv.ofInjective P.kernelEnveloping.toLinearMap P.kernelEnveloping_injective

private theorem kernel_fixed (k : P.zeroLevi.maximalCompact) :
    P.kernelRegular.groupAction k (P.kernelCoord 1) = P.kernelCoord 1 := by
  apply Subtype.ext
  change R.envelopingAdjoint (P.zeroLeviCompactMap k : G) (P.kernelEnveloping 1) = P.kernelEnveloping 1
  rw [map_one, map_one]

private theorem kernel_trivial (X : P.zeroLevi.complexLieAlgebra) :
    P.kernelRegular.lieAction (P.complexParabolicZeroLeviInclusion X) (P.kernelCoord 1) = 0 := by
  apply Subtype.ext
  change P.kernelRegularLie (P.complexParabolicZeroLeviInclusion X) (P.kernelEnveloping 1) = 0
  rw [P.kernelRegularLie_apply, P.retract_inclusion, map_one, mul_one, one_mul, sub_self]

private theorem kernel_step (Z : N) (a : A) :
    P.kernelRegular.lieAction Z.val (P.kernelCoord a) = P.kernelCoord (ι ℂ Z * a) := by
  apply Subtype.ext
  change P.kernelRegularLie Z.val (P.kernelEnveloping a) = P.kernelEnveloping (ι ℂ Z * a)
  rw [P.kernelRegularLie_apply, retractLie, LieHom.comp_apply, LieHom.mem_ker.mp Z.prop,
    map_zero, map_zero, mul_zero, sub_zero, map_mul, P.kernelEnveloping_generator]

/-- Split induction data for the real parabolic over the zero Levi. -/
def realSplitInduction : SplitPairInduction P.zeroLevi.harishChandraPair P.realParabolicPair (N) where
  proj := P.zeroProjection
  sect := P.zeroSection
  incl := (N).incl
  projK _ := rfl
  sectK _ := rfl
  projGeom := P.zeroProjection_isGeometric
  sectGeom := P.zeroSection_isGeometric
  split := P.zeroProjectionLie_inclusion
  kill Z := LieHom.mem_ker.mp Z.prop
  exact X h := ⟨⟨X, LieHom.mem_ker.mpr h⟩, rfl⟩
  one _ _ h := by obtain ⟨Y,hY,_⟩ := h; exact hY.1
  factor := P.kernelRegular
  coord := P.kernelCoord
  fixed := P.kernel_fixed
  trivial := P.kernel_trivial
  step := P.kernel_step

end Langlands.RealReductive.ParabolicPair

import Langlands.Representation.RealReductive.VoganRealDirections
import Langlands.Representation.RealReductive.VoganRealCohomology
import Langlands.Representation.RealReductive.Vogan.ThetaParabolicTensor
import Langlands.Representation.RealReductive.CuspidalStagesPairModule

/-! # Normalized real induction after induction in the zero Levi -/

noncomputable section
namespace Langlands.RealReductive.ParabolicPair
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w z
variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  {K : Type v} [Group K] [TopologicalSpace K] {L : Type u} [LieRing L] [LieAlgebra ℂ L]
  {B : HarishChandraPair K L} (i : B.RelativePairHom P.zeroLevi.harishChandraPair)
  (ν : P.ComplexDual)

local notation "D" => P.realSplitInduction
local notation "T" => P.realSplitInduction.pullLie i

section
variable (W : ModuleRep.{v,u,w} B)

/-- Action on the pullback with the normalized shift on its second component. -/
def normalizedPullLie : (T) →ₗ⁅ℂ⁆ Module.End ℂ W.Space where
  toFun X := W.lieAction X.val.1 + P.normalizedShift ν X.val.2 • LinearMap.id
  map_add' X Y := by
    change W.lieAction (X.val.1 + Y.val.1) +
      P.normalizedShift ν (X.val.2 + Y.val.2) • LinearMap.id = _
    rw [map_add, map_add, add_smul, add_add_add_comm]
  map_smul' c X := by
    change W.lieAction (c • X.val.1) + P.normalizedShift ν (c • X.val.2) • LinearMap.id = _
    rw [map_smul, map_smul, smul_eq_mul, mul_smul, smul_add, RingHom.id_apply]
  map_lie' {X Y} := by
    change W.lieAction ⁅X.val.1,Y.val.1⁆ + P.normalizedShift ν ⁅X.val.2,Y.val.2⁆ • LinearMap.id = _
    rw [P.normalizedShift_lie, zero_smul, add_zero, LieHom.map_lie]
    ext1 x
    simp only [LieRing.of_associative_ring_bracket,LinearMap.sub_apply,Module.End.mul_apply,
      LinearMap.add_apply,LinearMap.smul_apply,LinearMap.id_apply,map_add,map_smul,smul_add]
    rw [smul_comm (P.normalizedShift ν X.val.2) (P.normalizedShift ν Y.val.2)]
    abel

theorem normalizedPullLie_apply (X : T) (x : W.Space) : P.normalizedPullLie i ν W X x =
    W.lieAction X.val.1 x + P.normalizedShift ν X.val.2 • x := rfl

theorem normalizedPullLie_section (Y : L) (x : W.Space) :
    P.normalizedPullLie i ν W ((D).pullSectionLie i Y) x = W.lieAction Y x := by
  change W.lieAction Y x + P.normalizedShift ν
    (P.complexParabolicZeroLeviInclusion (i.lieHom Y)) • x = _
  rw [P.normalizedShift_inclusion, zero_smul, add_zero]

/-- The given module extended to the pullback by the normalized kernel character. -/
def normalizedPull : ModuleRep.{v,u,w} ((D).pullPair i) where
  Space := W.Space
  groupAction := W.groupAction
  lieAction := P.normalizedPullLie i ν W
  isGKModule := by
    refine ⟨W.isGKModule.1, W.isGKModule.2.1, ?_, ?_⟩
    · rintro γ _ ⟨Y,hY,rfl⟩ x l
      rw [P.normalizedPullLie_section]
      exact W.isGKModule.2.2.1 γ Y hY x l
    · intro k X x
      change W.groupAction k (W.lieAction X.val.1 x + P.normalizedShift ν X.val.2 • x) =
        W.lieAction (B.ad k X.val.1) (W.groupAction k x) +
        P.normalizedShift ν (P.realParabolicAdjoint (i.groupHom k) X.val.2) • W.groupAction k x
      rw [map_add,map_smul,W.isGKModule.2.2.2,P.normalizedShift_ad]

variable (hi : i.IsGeometric) (h₁ : ∀ γ x, B.IsTangent γ x → γ 0 = 1)

theorem normalizedPull_weight : ((D).pull i hi h₁).HasKernelCharacter (P.kernelWeight ν)
    (P.normalizedPull i ν W) := by
  intro Z x
  change W.Space at x
  change W.lieAction 0 x + P.normalizedShift ν Z.val • x = P.normalizedShift ν Z.val • x
  rw [map_zero, LinearMap.zero_apply, zero_add]

theorem normalizedPull_section : ((D).pull i hi h₁).onSection (P.normalizedPull i ν W) = W := by
  have hLie : (P.normalizedPullLie i ν W).comp ((D).pullSectionLie i) = W.lieAction := by
    ext1 Y
    exact LinearMap.ext (P.normalizedPullLie_section i ν W Y)
  have heq (d : L →ₗ⁅ℂ⁆ Module.End ℂ W.Space) (hd : B.IsGKModule W.groupAction d)
      (h : d = W.lieAction) : (⟨W.Space, W.groupAction, d, hd⟩ : ModuleRep B) = W := by
    subst d; rfl
  exact heq _ (((D).pull i hi h₁).onSection (P.normalizedPull i ν W)).isGKModule hLie

end

variable (hi : i.IsGeometric) (h₁ : ∀ γ x, B.IsTangent γ x → γ 0 = 1)
include hi h₁ in
/-- The pullback comparison with the normalized input constructed explicitly. -/
theorem derived_normalizedPull_iff (W : ModuleRep.{v,u,max u v w} B)
    (V : ModuleRep.{v,u,z} P.zeroLevi.harishChandraPair) (n : ℕ) :
    IsDerivedRightAdjointValue ((D).pullMap i) n (P.normalizedPull i ν W)
      (P.realParabolicCoefficient V ν) ↔ IsDerivedRightAdjointValue i n W V := by
  rw [derived_coefficient_iff.{u,v,w,z} P ν i hi h₁ (P.normalizedPull_weight i ν W hi h₁),
    P.normalizedPull_section]

include hi h₁ in
/-- A normalized real parabolic induction following a derived induction in the zero Levi. -/
theorem derived_normalizedPull (σ : HilbertRepresentation.{v,max u v w} P.zeroLeviSubgroup)
    (ha : IsAdmissibleLC σ.action P.zeroLevi.maximalCompact)
    {W : ModuleRep.{v,u,max u v w} B} {n : ℕ}
    (h : IsDerivedRightAdjointValue i n W (hilbertPairModule P.zeroLevi σ)) :
    IsDerivedRightAdjointValue (P.realInductionMap ((D).pullMap i)) n (P.normalizedPull i ν W)
      (hilbertPairModule R (P.normalizedInduction σ ν)) := by
  apply derived_realParabolicInducedHC.{u,v,w} P σ ν ha
  exact (derived_normalizedPull_iff.{u,v,w,max u v w} P i ν hi h₁ W _ n).mpr h

variable (Q : VoganThetaParabolic P.zeroLevi)

/-- The inclusion for the real parabolic followed down to a theta-stable
parabolic of the zero Levi. -/
def cuspidalMap := P.realInductionMap ((D).pullMap Q.standardMap)

theorem cuspidalMap_isGeometric : (P.cuspidalMap Q).IsGeometric :=
  (P.realParabolicZuckermanMap_isGeometric.comp P.realParabolicCoinductionMap_isGeometric).comp
    ((D).pullMap_isGeometric Q.standardMap Q.standardMap_isGeometric)

/-- The determinant-twisted theta input with the normalized real shift. -/
def cuspidalInput (W : ModuleRep.{v,u,w} Q.levi.group.harishChandraPair) :=
  P.normalizedPull Q.standardMap ν (Q.standardInput W)

theorem cuspidal_derived (σ : HilbertRepresentation.{v,max u v w} P.zeroLeviSubgroup)
    (ha : IsAdmissibleLC σ.action P.zeroLevi.maximalCompact)
    {W : ModuleRep.{v,u,max u v w} Q.levi.group.harishChandraPair}
    (h : Q.IsStandardInduction W (hilbertPairModule P.zeroLevi σ)) :
    IsDerivedRightAdjointValue (P.cuspidalMap Q) Q.degree (P.cuspidalInput ν Q W)
      (hilbertPairModule R (P.normalizedInduction σ ν)) :=
  derived_normalizedPull.{u,v,w} P Q.standardMap ν Q.standardMap_isGeometric
    (fun _ _ ht => Q.intermediateTangent_one ht) σ ha
    ((VoganThetaParabolic.isStandardInduction_iff_derived.{u,v,w,max u v w} Q W _).mp h)

end Langlands.RealReductive.ParabolicPair

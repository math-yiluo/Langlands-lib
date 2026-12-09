import Langlands.Representation.Archimedean.GKModule
import Langlands.Representation.RealReductive.Vogan.ThetaStableData
import Mathlib.RepresentationTheory.Intertwining

/-! # Fine compact types and the transfer of compact types

The fine type tests use the reduced restricted roots of the minimal
parabolic. Transfer to the ambient compact group uses the highest weight
shift and the occurrence condition of Vogan (1981), Definition 6.5.5.
-/

noncomputable section

set_option autoImplicit false

open scoped TensorProduct

namespace Langlands.RealReductive

open Langlands.Archimedean HarishChandraPair

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w w'

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- The pair for the maximal compact group, with the adjoint action and
tangent vectors of the ambient pair restricted to the compact Lie algebra. -/
def RealReductiveGroup.compactPair (R : RealReductiveGroup 𝔸 G) :
    HarishChandraPair R.maximalCompact R.kAlgebra where
  kAlgebra := ⊤
  realForm := R.kAlgebra.incl ⁻¹' R.harishChandraPair.realForm
  ad := R.pairAdjoint.subrepresentation R.kAlgebra.toSubmodule
    (fun k _ hX => R.pairAdjoint_mem_kAlgebra k hX)
  ad_lie k X Y := Subtype.ext (R.pairAdjoint_lie k X Y)
  ad_mem_kAlgebra _ _ _ := LieSubalgebra.mem_top _
  IsTangent γ X := R.IsPairTangent γ X

/-- A pure tensor in the complexified compact Lie algebra. -/
def RealReductiveGroup.compactTmul (R : RealReductiveGroup 𝔸 G) (z : ℂ)
    (X : R.realKAlgebra) : R.kAlgebra :=
  ⟨z ⊗ₜ[ℝ] (X : R.lieAlgebra), Submodule.tmul_mem_baseChange_of_mem _ X.2⟩

/-- A compact type is a finite-dimensional irreducible module of the compact pair. -/
structure VoganCompactType (R : RealReductiveGroup 𝔸 G) where
  module : ModuleRep.{v, u, w} R.compactPair
  finite : FiniteDimensional ℂ module.Space
  irreducible : IsIrreducibleGKModule module.groupAction module.lieAction

namespace VoganCompactType

variable (μ : VoganCompactType.{u, v, w} R)

/-- Isomorphism of compact types. -/
abbrev IsEquivalent (τ : VoganCompactType.{u, v, w'} R) : Prop :=
  μ.module.IsEquivalent τ.module

/-- Compact-group intertwiners into the restriction of a pair module. -/
abbrev intertwiners (X : ModuleRep.{v, u, w'} R.harishChandraPair) :=
  μ.module.groupAction.IntertwiningMap X.groupAction

/-- Occurrence of the compact type in the compact restriction. -/
def OccursIn (X : ModuleRep.{v, u, w'} R.harishChandraPair) : Prop :=
  ∃ f : μ.intertwiners X, f ≠ 0

/-- Multiplicity one on restriction to the compact group. -/
def OccursOnceIn (X : ModuleRep.{v, u, w'} R.harishChandraPair) : Prop :=
  Module.finrank ℂ (μ.intertwiners X) = 1

/-- A highest weight for the positive roots selected by the regular element
`H₀` of the compact Cartan. -/
def HasHighestWeight (C : LieSubalgebra ℂ R.kAlgebra) (H₀ : C) (weight : Module.Dual ℂ C) : Prop :=
  ∃ x : μ.module.Space, x ≠ 0 ∧
    (∀ H : C, μ.module.lieAction (H : R.kAlgebra) x = weight H • x) ∧
    ∀ α : Module.Dual ℂ C, 0 < (α H₀).re →
      ∀ Y ∈ cartanWeightSpace C.toSubmodule α, μ.module.lieAction Y x = 0

end VoganCompactType

/-- The positive generator and normalized split coroot of the real rank-one
embedding. The negative generator is `−θE`. -/
structure VoganRealRootTriple (P : ParabolicPair R) (α : Module.Dual ℝ P.splitPart) where
  positive : R.lieAlgebra
  positive_mem : (positive : 𝔸) ∈ P.rootSpace α
  coroot : P.splitPart
  coroot_value : α coroot = 2
  bracket : ((⁅positive, -R.lieCartan positive⁆ : R.lieAlgebra) : 𝔸) = (coroot : 𝔸)

/-- The real compact generator `E + θE` of the real rank-one embedding. -/
def VoganRealRootTriple.compactGenerator {P : ParabolicPair R}
    {α : Module.Dual ℝ P.splitPart} (D : VoganRealRootTriple P α) : R.realKAlgebra :=
  ⟨D.positive + R.lieCartan D.positive, by
    rw [R.mem_realKAlgebra_iff_lieCartan, map_add]
    have h : R.lieCartan (R.lieCartan D.positive) = D.positive := by
      apply Subtype.ext
      change -R.dagger (-R.dagger (D.positive : 𝔸)) = (D.positive : 𝔸)
      rw [R.dagger.linear.map_neg, neg_neg, R.dagger.apply_apply]
    rw [h, add_comm]⟩

namespace VoganThetaParabolic

variable (Q : VoganThetaParabolic R)

/-- For a common split subspace, a restricted Levi root is real if it lifts
to an ordinary Levi root vanishing on the compact factor of the Cartan. -/
def HasRealRootLift (C : VoganCartan R) (P : ParabolicPair Q.levi.group)
    (α : Module.Dual ℝ P.splitPart) : Prop :=
  P.splitPart = C.ambientSplitLie ∧
  ∃ β : Module.Dual ℂ C.complexLie, C.IsRoot β ∧
    C.rootSpace β ≤ LinearMap.range Q.levi.complexInclusion.toLinearMap ∧
    (∀ X : C.compactLie, β (C.ofReal ⟨X, X.2.1⟩) = 0) ∧
    ∀ Y : P.splitPart, ∃ X : C.splitLie,
      ((X : R.lieAlgebra) : 𝔸) = (Y : 𝔸) ∧ β (C.ofReal ⟨X, X.2.1⟩) = (α Y : ℂ)

end VoganThetaParabolic

namespace VoganCharacterData

variable (γ : VoganCharacterData R)

/-- Fineness for the minimal pair of the associated real Levi. The two tests use the
compact generator of a real root and the compact centralizer of the root
hyperplane for a complex root. -/
def IsFineCompactType (Q : VoganThetaParabolic R) (P : ParabolicPair Q.levi.group)
    (δ : P.zeroLeviSubgroup →* ℂˣ) (ν : P.ComplexDual)
    (μ : VoganCompactType.{u, v, w} Q.levi.group) : Prop :=
  γ.HasThetaStableData Q P δ ν ∧
  ∀ α, P.IsReducedRoot α →
    (Q.HasRealRootLift γ.cartan P α →
      Nonempty (VoganRealRootTriple P α) ∧
      ∀ (D : VoganRealRootTriple P α) (c : ℂ) (x : μ.module.Space), x ≠ 0 →
        μ.module.lieAction (Q.levi.group.compactTmul Complex.I D.compactGenerator) x = c • x →
        c = 0 ∨ c = 1 ∨ c = -1) ∧
    (¬ Q.HasRealRootLift γ.cartan P α →
      ∀ X : Q.levi.group.realKAlgebra,
        (∀ H : P.splitPart, α H = 0 → Commute ((X : Q.levi.group.lieAlgebra) : 𝔸) H) →
        (X : Q.levi.group.lieAlgebra) ∈ LieAlgebra.derivedSeries ℝ Q.levi.group.lieAlgebra 1 →
        μ.module.lieAction (Q.levi.group.compactTmul 1 X) = 0)

/-- The fine Levi types in `A_L(δ)` contain the inducing character on the
zero Levi of the minimal pair. -/
def IsFineCompactLabel (Q : VoganThetaParabolic R) (P : ParabolicPair Q.levi.group)
    (δ : P.zeroLeviSubgroup →* ℂˣ) (ν : P.ComplexDual)
    (μ : VoganCompactType.{u, v, w} Q.levi.group) : Prop :=
  γ.IsFineCompactType Q P δ ν μ ∧
  ∃ x : μ.module.Space, x ≠ 0 ∧
    ∀ m : P.zeroLeviSubgroup,
      ∃ hm : (m : R.complexLieNormalizer Q.lie) ∈ Q.levi.group.maximalCompact,
        μ.module.groupAction ⟨m, hm⟩ x = (δ m : ℂ) • x

end VoganCharacterData

/-- A common compact Cartan and compatible positive roots for the transfer
from the real Levi's compact group to the ambient compact group. -/
structure VoganCompactTransfer (Q : VoganThetaParabolic R) (C : VoganCartan R) where
  leviCartan : LieSubalgebra ℂ Q.levi.group.kAlgebra
  ambientCartan : LieSubalgebra ℂ R.kAlgebra
  levi_isCartan : ∃ T : LieSubalgebra ℝ Q.levi.group.realKAlgebra,
    T.IsCartanSubalgebra ∧
    Q.levi.group.complexSpan (T.toSubmodule.map Q.levi.group.realKAlgebra.toSubmodule.subtype) =
      leviCartan.toSubmodule.map Q.levi.group.kAlgebra.toSubmodule.subtype
  ambient_isCartan : ambientCartan.IsCartanSubalgebra
  identify : leviCartan ≃ₗ[ℂ] ambientCartan
  identify_eq : ∀ H : leviCartan,
    ((identify H : R.kAlgebra) : R.complexLieAlgebra) =
      Q.levi.complexInclusion (H : Q.levi.group.kAlgebra)
  containsCompactFactor : R.complexSpan C.compactLie ≤
    ambientCartan.toSubmodule.map R.kAlgebra.toSubmodule.subtype
  regular : ambientCartan
  regular_eval : ∀ α : Module.Dual ℂ ambientCartan, α ≠ 0 →
    cartanWeightSpace ambientCartan.toSubmodule α ≠ ⊥ →
      (α regular).im = 0 ∧ (α regular).re ≠ 0
  leviRegular_eval : ∀ α : Module.Dual ℂ leviCartan, α ≠ 0 →
    cartanWeightSpace leviCartan.toSubmodule α ≠ ⊥ →
      (α (identify.symm regular)).im = 0 ∧ (α (identify.symm regular)).re ≠ 0
  positiveOnNilradical : ∀ α : Module.Dual ℂ ambientCartan, α ≠ 0 →
    ∀ Y ∈ cartanWeightSpace ambientCartan.toSubmodule α,
      Y ≠ 0 → (Y : R.complexLieAlgebra) ∈ Q.ambientNilradical → 0 < (α regular).re
  noncompactAd : ∀ k : Q.levi.group.maximalCompact, ∀ Y ∈ Q.noncompactNilradical,
    R.pairAdjoint (Q.levi.compactInclusion k) Y ∈ Q.noncompactNilradical
  noncompactBracket : ∀ H : ambientCartan, ∀ Y ∈ Q.noncompactNilradical,
    ⁅((H : R.kAlgebra) : R.complexLieAlgebra), Y⁆ ∈ Q.noncompactNilradical

/-- The ambient compact type has the shifted highest weight, and its
restriction contains the Levi type twisted by the noncompact determinant. -/
def VoganCompactTransfer.IsTransfer {Q : VoganThetaParabolic R} {C : VoganCartan R}
    (D : VoganCompactTransfer Q C) (μ : VoganCompactType.{u, v, w} Q.levi.group)
    (τ : VoganCompactType.{u, v, w'} R) : Prop :=
  (∃ (weightL : Module.Dual ℂ D.leviCartan) (weightG : Module.Dual ℂ D.ambientCartan),
    μ.HasHighestWeight D.leviCartan (D.identify.symm D.regular) weightL ∧
    τ.HasHighestWeight D.ambientCartan D.regular weightG ∧
    ∀ H : D.ambientCartan, weightG H = weightL (D.identify.symm H) +
      determinantDifferential Q.noncompactNilradical
        ((H : R.kAlgebra) : R.complexLieAlgebra) (D.noncompactBracket H)) ∧
  ∃ f : μ.module.Space →ₗ[ℂ] τ.module.Space, f ≠ 0 ∧
    ∀ k x, f (LinearMap.det ((R.pairAdjoint (Q.levi.compactInclusion k)).restrict (D.noncompactAd k)) •
        μ.module.groupAction k x) = τ.module.groupAction (Q.levi.compactInclusion k) (f x)

end Langlands.RealReductive

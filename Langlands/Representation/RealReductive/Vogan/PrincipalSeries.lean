import Langlands.Representation.RealReductive.Induction
import Langlands.Representation.RealReductive.Vogan.CuspidalData

/-! # The principal series before cohomological induction

Induction from the minimal parabolic factors through the parabolic selected by
the negative real exponent. The inner induction is unitary, and its irreducible
summands induce the Levi modules used for the refined standard modules.
-/

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace

namespace Langlands.RealReductive

open Langlands.Archimedean HarishChandraPair

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w w' i

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- The one-dimensional Hilbert representation afforded by a continuous character. -/
def HilbertRepresentation.ofCharacter (χ : G →* ℂˣ) (hχ : Continuous χ) :
    HilbertRepresentation.{v, 0} G where
  Space := ℂ
  action :=
    { toFun := fun g => (χ g : ℂ) • ContinuousLinearMap.id ℂ ℂ
      map_one' := by
        apply ContinuousLinearMap.ext
        intro x
        simp
      map_mul' := by
        intro g h
        apply ContinuousLinearMap.ext
        intro x
        simp [smul_eq_mul, mul_assoc, mul_left_comm] }
  continuous_action := by
    change Continuous fun p : G × ℂ => (χ p.1 : ℂ) * p.2
    exact ((Units.continuous_val.comp hχ).comp continuous_fst).mul continuous_snd

/-- The normalized induced Hilbert action is the extension of left translation
from the dense image of the smooth induced model. -/
def ParabolicPair.IsNormalizedInduction (P : ParabolicPair R)
    (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (ν : P.ComplexDual)
    (π : HilbertRepresentation.{v, w'} G) : Prop :=
  ∃ e : π.Space ≃ₗᵢ[ℂ] P.normalizedInductionSpace σ ν,
    ∀ g F, e (π.action g (e.symm (P.normalizedInductionEmbed σ ν F))) =
      P.normalizedInductionEmbed σ ν (P.normalizedInductionTranslation σ ν g F)

/-- The induction stages for a parabolic exponent. The outer regular element
represents `−Re ν` under the trace form. The inner pair lies in `M¹` and uses
the intersections of the original split part and nilradical with its Lie algebra. -/
structure VoganUnitaryStage (P : ParabolicPair R) (ν : P.ComplexDual) where
  outer : ParabolicPair R
  outerSplit_le : outer.splitPart ≤ P.splitPart
  outerRegular : ∀ X : P.splitPart, traceForm outer.regular X = -(ν X).re
  outerContains : P.inductionSubgroup ≤ outer.inductionSubgroup
  zeroLevi : RealReductiveSubgroup R outer.zeroLeviSubgroup
  zeroLevi_realizes : outer.IsZeroLeviRealization zeroLevi
  inner : ParabolicPair zeroLevi.group
  innerSplit : inner.splitPart = P.splitPart ⊓ zeroLevi.group.lieAlgebra.toSubmodule
  innerNilradical : inner.nilradical = P.nilradical ⊓ zeroLevi.group.lieAlgebra.toSubmodule
  innerZeroLevi : inner.zeroLeviSubgroup.map outer.zeroLeviSubgroup.subtype = P.zeroLeviSubgroup

namespace VoganUnitaryStage

variable {P : ParabolicPair R} {ν : P.ComplexDual} (D : VoganUnitaryStage P ν)

/-- The exponent on the outer split part `𝔞¹`. -/
def outerExponent : D.outer.ComplexDual :=
  (show P.splitPart →ₗ[ℝ] ℂ from ν).comp (Submodule.inclusion D.outerSplit_le)

/-- The exponent on the inner split part `𝔞⁰`. -/
def innerExponent : D.inner.ComplexDual :=
  (show P.splitPart →ₗ[ℝ] ℂ from ν).comp
    (Submodule.inclusion (show D.inner.splitPart ≤ P.splitPart from D.innerSplit ▸ inf_le_left))

/-- The inner zero Levi is identified with the original zero Levi by inclusion. -/
def zeroLeviInclusion : D.inner.zeroLeviSubgroup →* P.zeroLeviSubgroup :=
  (D.outer.zeroLeviSubgroup.subtype.comp D.inner.zeroLeviSubgroup.subtype).codRestrict
    P.zeroLeviSubgroup fun m =>
      D.innerZeroLevi ▸ Subgroup.mem_map_of_mem D.outer.zeroLeviSubgroup.subtype m.2

/-- The original inducing representation on the inner zero Levi. -/
def inducingRepresentation (δ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) :
    HilbertRepresentation.{v, w} D.inner.zeroLeviSubgroup where
  Space := δ.Space
  action := δ.action.comp D.zeroLeviInclusion
  continuous_action := by
    change Continuous fun p : D.inner.zeroLeviSubgroup × δ.Space =>
      δ.action (D.zeroLeviInclusion p.1) p.2
    have h : Continuous D.zeroLeviInclusion :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    exact δ.continuous_action.comp ((h.comp continuous_fst).prodMk continuous_snd)

end VoganUnitaryStage

/-- The given Hilbert representation is the orthogonal sum of the irreducible
representations, via isometric equivariant inclusions. -/
def HilbertRepresentation.IsOrthogonalSumOf {ι : Type i} [Fintype ι]
    (δ : HilbertRepresentation.{v, w} G) (pieces : ι → HilbertRepresentation.{v, w'} G) : Prop :=
  ∃ j : (a : ι) → (pieces a).Space →ₗᵢ[ℂ] δ.Space,
    (∀ a, (pieces a).IsIrreducible ∧
      ∀ g x, j a ((pieces a).action g x) = δ.action g (j a x)) ∧
    (∀ a b, a ≠ b → ∀ x y, ⟪j a x, j b y⟫_ℂ = 0) ∧
    Function.Surjective (fun x : (a : ι) → (pieces a).Space => ∑ a, j a (x a))

/-- The sum of the equivariant inclusions identifies a finite direct sum
with the pair module. -/
def IsPairModuleDirectSum {ι : Type i} [Fintype ι]
    (W : ModuleRep.{v, u, w} R.harishChandraPair)
    (pieces : ι → ModuleRep.{v, u, w'} R.harishChandraPair) : Prop :=
  ∃ j : (a : ι) → (pieces a).Space →ₗ[ℂ] W.Space,
    (∀ a, (pieces a).Intertwines W (j a)) ∧
    Function.Bijective (fun x : (a : ι) → (pieces a).Space => ∑ a, j a (x a))

/-- A normalized induction and its summands obtained by inducing the irreducible
pieces of a unitary stage. The initial and staged inductions are equivalent,
and their Harish-Chandra models give the specified finite direct sum. -/
def ParabolicPair.IsStagedInductionDecomposition {ι : Type i} [Fintype ι]
    (P : ParabolicPair R) (δ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup)
    (ν : P.ComplexDual) (W : ModuleRep.{v, u, w'} R.harishChandraPair)
    (pieces : ι → ModuleRep.{v, u, w'} R.harishChandraPair) : Prop :=
  ∃ (D : VoganUnitaryStage P ν)
    (π : HilbertRepresentation.{v, max u v w w'} G)
    (δ₁ : HilbertRepresentation.{v, max u v w w'} D.outer.zeroLeviSubgroup)
    (π₁ : HilbertRepresentation.{v, max u v w w'} G)
    (unitaryPieces : ι → HilbertRepresentation.{v, max u v w w'} D.outer.zeroLeviSubgroup)
    (inducedPieces : ι → HilbertRepresentation.{v, max u v w w'} G),
    (∀ X : D.inner.splitPart, (D.innerExponent X).re = 0) ∧
    P.IsNormalizedInduction δ ν π ∧ R.IsHarishChandraModel π.toFrechet W ∧
    D.inner.IsNormalizedInduction (D.inducingRepresentation δ) D.innerExponent δ₁ ∧
    δ₁.IsUnitary ∧ δ₁.IsOrthogonalSumOf unitaryPieces ∧
    D.outer.IsNormalizedInduction δ₁ D.outerExponent π₁ ∧ π.IsEquivalent π₁ ∧
    (∀ a, D.outer.IsNormalizedInduction (unitaryPieces a) D.outerExponent (inducedPieces a) ∧
      R.IsHarishChandraModel (inducedPieces a).toFrechet (pieces a)) ∧
    IsPairModuleDirectSum W pieces

/-- The inducing principal series of the real Levi and its decomposition.
The association fixes the minimal pair, the fine inducing character and the
negative split exponent. The input of normalized induction is the character line. -/
def VoganCharacterData.IsInducingPrincipalSeriesDecomposition {ι : Type i} [Fintype ι]
    (γ : VoganCharacterData R) (Q : VoganThetaParabolic R) (P : ParabolicPair Q.levi.group)
    (δ : P.zeroLeviSubgroup →* ℂˣ) (ν : P.ComplexDual)
    (W : ModuleRep.{v, u, w} Q.levi.group.harishChandraPair)
    (pieces : ι → ModuleRep.{v, u, w} Q.levi.group.harishChandraPair) : Prop :=
  γ.HasThetaStableData Q P δ ν ∧
  ∃ hδ : Continuous δ,
    P.IsStagedInductionDecomposition (HilbertRepresentation.ofCharacter δ hδ) ν W pieces

end Langlands.RealReductive

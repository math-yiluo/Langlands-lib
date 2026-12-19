import Langlands.Representation.RealReductive.ParabolicSplitSpanning
import Langlands.Representation.RealReductive.HarishChandraModuleEquivalence
import Langlands.Representation.RealReductive.NormalizedInductionSmoothComparisonProof
import Langlands.Representation.RealReductive.GKCompositionFactorSum
import Langlands.Representation.RealReductive.LanglandsDecompositionProof
import Langlands.Representation.RealReductive.MinimalPrincipalSeriesInducingCharacter

/-! # Translation of induction at a unique split weight and Levi block -/

noncomputable section
set_option autoImplicit false
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.Algebra Langlands.Algebra.HarishChandra
open scoped TensorProduct
open private centerFinite_tensor from
  Langlands.Representation.RealReductive.HarishChandraTranslationExactness
namespace Langlands.RealReductive.ParabolicPair
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w t
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} (P : ParabolicPair R)

local notation "hz" => Langlands.RealReductive.zeroLeviLieAlgebra
variable (p : R.envelopingCenter →ₐ[ℂ] Subalgebra.center ℂ
    (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] P.leviLieSubalgebra)))
    (hp : ∀ z : R.envelopingCenter,
      z.val - LieEnvelopingEquiv.map P.complexLeviInclusion (p z).val ∈
        generatorRightIdeal P.complexNilradical.toSubmodule)

/-- Character obtained by parabolic projection followed by specialization
of the split parameter and evaluation by the zero Levi character. -/
def inducedBlockCharacter (ν : P.ComplexDual) (γ : P.zeroLevi.envelopingCenter →ₐ[ℂ] ℂ) :
    R.envelopingCenter →ₐ[ℂ] ℂ :=
  (γ.comp (P.leviCenterSpecialization hz ν)).comp p

include hp in
theorem mem_inducedBlock (τ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup)
    (μ : P.ComplexDual) (γ : P.zeroLevi.envelopingCenter →ₐ[ℂ] ℂ) (hI : R.IsInnerType)
    (hγ : HasInfinitesimalCharacterOnHarishChandraModule P.zeroLevi τ.toFrechet γ)
    (x : (hilbertGKModule R (P.normalizedInduction τ μ)).Space) :
    x ∈ generalizedEigenspace (hilbertGKModule R (P.normalizedInduction τ μ)).lieAction
      (P.inducedBlockCharacter p μ γ) := by
  obtain ⟨_, d, hd, h⟩ := P.hasInfinitesimalCharacterOnHarishChandraModule_of_centerProjection
    (σ := τ) (ν := μ) normalizedInductionSmoothComparison hz hI hγ p hp
  have he := hd.lieAction_eq
    (isHarishChandraModuleOf_harishChandra R (P.normalizedInduction τ μ).toFrechet)
  rw [he] at h
  apply mem_generalizedEigenspace.mpr
  intro z
  refine ⟨1, ?_⟩
  have hc : UniversalEnvelopingAlgebra.lift ℂ
      (hilbertGKModule R (P.normalizedInduction τ μ)).lieAction z.val =
      P.inducedBlockCharacter p μ γ z • (1 : Module.End ℂ
        (hilbertGKModule R (P.normalizedInduction τ μ)).Space) :=
    (h z).trans (Algebra.algebraMap_eq_smul_one _)
  rw [hc, sub_self, pow_one, LinearMap.zero_apply]

/-- The zero Levi module of a layer in Harish-Chandra module notation. -/
abbrev layerModule (B : ModuleRep.{v,u,w} P.zeroLevi.harishChandraPair) :
    GKModule.{u,v,w} P.zeroLevi where
  Space := B.Space
  compactAction := B.groupAction
  lieAction := B.lieAction
  compatible := B.isGKModule

private theorem coefficient_intertwines (B C : ModuleRep.{v,u,w} P.zeroLevi.harishChandraPair)
    (ν : P.ComplexDual) (e : B.Space →ₗ[ℂ] C.Space)
    (he : (P.layerModule B).IsIntertwiner (P.layerModule C) e) :
    (P.realParabolicCoefficient B ν).Intertwines (P.realParabolicCoefficient C ν) e := by
  refine ⟨he.1, fun a x => ?_⟩
  exact lift_apply_map_of_intertwines B.lieAction C.lieAction e he.2
    (P.leviEvaluationProjection hz ν
      (UniversalEnvelopingAlgebra.ι ℂ (P.complexParabolicLeviProjection a))) x

namespace CoefficientFiltration
variable {P} {W : ModuleRep.{v,u,w} P.realParabolicPair} {ι : Type t}
  (D : P.CoefficientFiltration W ι)

include hp in
set_option maxHeartbeats 700000 in
/-- If only one nonzero generalized block on one layer induces the specified
character, that block gives an isolated coefficient whenever the layer lifts. -/
theorem isolatedCoefficient_of_uniqueBlock [Finite ι]
    (χ : R.envelopingCenter →ₐ[ℂ] ℂ) (hM : P.zeroLevi.IsInnerType)
    (hfin : ∀ j x, IsEnvelopingCenterFinite P.zeroLevi (D.layer j).lieAction x)
    (i : ι) (γ : P.zeroLevi.envelopingCenter →ₐ[ℂ] ℂ)
    (honly : ∀ j (δ : P.zeroLevi.envelopingCenter →ₐ[ℂ] ℂ),
      generalizedEigenspace (D.layer j).lieAction δ ≠ ⊥ →
      P.inducedBlockCharacter p (D.parameter j) δ = χ → j = i ∧ δ = γ)
    (B : ModuleRep.{v,u,w} P.zeroLevi.harishChandraPair)
    (hB : ((P.layerModule (D.layer i)).generalizedCentralBlock γ hM).IsEquivalent (P.layerModule B))
    (hlift : ∀ y, ∃ x ∈ D.level i, D.proj i x = y) :
    P.IsolatedCoefficientSubquotient W (P.realParabolicCoefficient B (D.parameter i)) χ := by
  let S := generalizedEigenspace (D.layer i).lieAction γ
  obtain ⟨e, he⟩ := hB.symm
  let f : B.Space →ₗ[ℂ] (D.layer i).Space := S.subtype.comp e.toLinearMap
  have hf : (P.layerModule B).IsIntertwiner (P.layerModule (D.layer i)) f :=
    ⟨fun k x => congrArg Subtype.val (he.1 k x), fun a x => congrArg Subtype.val (he.2 a x)⟩
  have hmatch (j : ι) (δ : P.zeroLevi.envelopingCenter →ₐ[ℂ] ℂ)
      (hδ : ∀ z, δ (P.leviCenterSpecialization hz (D.parameter j) (p z)) = χ z)
      (hne : generalizedEigenspace (D.layer j).lieAction δ ≠ ⊥) : j = i ∧ δ = γ :=
    honly j δ hne (AlgHom.ext hδ)
  refine D.isolatedCoefficientSubquotient p hp χ hfin i ?_ f
    (P.coefficient_intertwines B (D.layer i) _ f hf)
    (S.injective_subtype.comp e.injective) ?_ (fun z => hlift (f z))
  · intro j hj
    apply bot_unique
    refine iSup_le fun δ => iSup_le fun hδ => ?_
    by_contra hn
    exact hj (hmatch j δ hδ (fun heq => hn heq.le)).1
  · refine iSup_le fun δ => iSup_le fun hδ => ?_
    by_cases h : generalizedEigenspace (D.layer i).lieAction δ = ⊥
    · rw [h]
      exact bot_le
    obtain rfl := (hmatch i δ hδ h).2
    intro x hx
    obtain ⟨b, hb⟩ := e.surjective (⟨x, hx⟩ : S)
    exact ⟨b, congrArg Subtype.val hb⟩

end CoefficientFiltration

end Langlands.RealReductive.ParabolicPair

import Langlands.Representation.RealReductive.CompactCartanTensorWeights
import Langlands.Representation.RealReductive.CompactCartanLowestKTypeDominance
import Langlands.Representation.RealReductive.CoefficientAsymptoticsStatement
import Langlands.Representation.RealReductive.ComplexNilradical
import Langlands.Representation.RealReductive.DiscreteSeriesParametrizationStatement

noncomputable section

set_option autoImplicit false

open scoped TensorProduct

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- The unnormalized weights of the minimal nilradical coinvariants, tested
on eigenfunctionals, lie strictly above the half sum away from zero. -/
def GKModule.HasStrictCoinvariants (X : GKModule.{u, v, w} R) : Prop :=
  ∀ (P : ParabolicPair R), P.IsMinimal →
  ∀ (f : X.Space →ₗ[ℂ] ℂ), f ≠ 0 → X.nilradicalPower P 1 ≤ f.ker →
  ∀ η : P.splitPart →ₗ[ℝ] ℂ,
    (∀ (H : P.splitPart) (x : X.Space),
      f (X.lieAction ((1 : ℂ) ⊗ₜ[ℝ] (⟨(H : 𝔸), P.splitPart_le H.2⟩ : R.lieAlgebra)) x) =
        η H * f x) →
    ∀ H ∈ P.closedPositiveChamber, H ≠ 0 → P.rho H < (η H).re

namespace RealReductiveGroup

/-- The partition count for noncompact positive roots, with repetitions allowed. -/
def blattnerPartitions {𝔱 : LieSubalgebra ℝ R.lieAlgebra}
    (N : Set (𝔱 →ₗ[ℝ] ℂ)) (β : 𝔱 →ₗ[ℝ] ℂ) : ℕ :=
  Nat.card {m : Multiset (𝔱 →ₗ[ℝ] ℂ) // (∀ α ∈ m, α ∈ N) ∧ m.sum = β}

/-- Blattner multiplicities for all compact highest spaces, including vanishing
outside the dominant integral weights. -/
def HasBlattnerSpectrum (R : RealReductiveGroup 𝔸 G) (𝔱 : LieSubalgebra ℝ R.lieAlgebra)
    (lam : 𝔱 →ₗ[ℝ] ℂ) {V : Type w} [AddCommGroup V] [Module ℂ V]
    (d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V) : Prop :=
  let P := R.positiveRootsOfForm 𝔱 lam
  let C := R.compactPositiveRoots P
  let N := P \ C
  ∃ (act : R.compactWeylGroup 𝔱 → (𝔱 →ₗ[ℝ] ℂ) → (𝔱 →ₗ[ℝ] ℂ))
    (sgn : R.compactWeylGroup 𝔱 → ℤ),
    (∀ (n : weylNormalizer (Subgroup.connectedComponentOfOne G) (R.compactCartanSubgroup 𝔱))
        (hn : ∀ X ∈ 𝔱.toSubmodule, R.adjoint (n : G) X ∈ 𝔱.toSubmodule)
        (hn' : ∀ X ∈ 𝔱, R.adjoint (n : G)⁻¹ X ∈ 𝔱),
        act (QuotientGroup.mk n) = R.weylAct 𝔱 n hn' ∧
        (sgn (QuotientGroup.mk n) : ℝ) = LinearMap.det ((R.adjoint (n : G)).toLinearMap.restrict hn)) ∧
    ∀ ν : 𝔱 →ₗ[ℝ] ℂ,
      let U := R.compactCartanHighestWeightSpace C d ν
      FiniteDimensional ℂ U ∧
      (¬ R.IsCompactCartanDominantIntegralWeight 𝔱 P ν → U = ⊥) ∧
      (R.IsCompactCartanDominantIntegralWeight 𝔱 P ν →
        (Module.finrank ℂ U : ℤ) = ∑ᶠ s : R.compactWeylGroup 𝔱,
          sgn s * (blattnerPartitions N (act s (ν + rho C) - (lam + (rho P - rho C))) : ℤ))

/-- Algebraic data for globalization at a compact Cartan parameter. -/
def IsBlattnerModel (R : RealReductiveGroup 𝔸 G) (𝔱 : LieSubalgebra ℝ R.lieAlgebra)
    (lam : 𝔱 →ₗ[ℝ] ℂ) (X : GKModule.{u, v, w} R) : Prop :=
  X.IsIrreducible ∧ X.IsAdmissible ∧
  R.harishChandraPair.IsUnitarizable X.compactAction X.lieAction ∧
  X.HasStrictCoinvariants ∧ R.HasBlattnerSpectrum 𝔱 lam X.lieAction ∧
  let ι := R.compactPartInclusion 𝔱
  ∃ χ : R.envelopingCenter →ₐ[ℂ] ℂ,
    R.IsInfinitesimalCharacterOfParameter 𝔱
      ((· ∘ₗ ι) '' R.positiveRootsOfForm 𝔱 lam) (lam ∘ₗ ι) 0 χ ∧
    ∀ z : R.envelopingCenter, Langlands.Archimedean.envelopingAction X.lieAction z =
      algebraMap ℂ (Module.End ℂ X.Space) (χ z)

end RealReductiveGroup
end Langlands.RealReductive

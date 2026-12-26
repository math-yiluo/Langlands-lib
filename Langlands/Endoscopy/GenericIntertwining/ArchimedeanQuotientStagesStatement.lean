import Langlands.Endoscopy.GenericIntertwining.ArchimedeanCuspidalStatement

/-! # Discrete series induction as a quotient of minimal principal series -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive _root_.Topology

universe u v b

/-- For a cuspidal parabolic pair `P` with a generic cell and a unitary
irreducible discrete series `σ` of its zero Levi, there are a minimal parabolic
pair `P₀` with a finite family of generic cells for the same Whittaker character, an
irreducible unitary representation `δ` of the zero Levi of `P₀`, an exponent
`ξ` and a linear map `ι` of exponents, and for each exponent `x` of `P` a linear
map `T x` from the smooth induction of `δ` at `ξ + ι x` onto the smooth
induction of `σ` at `x`. Each `T x` intertwines left translation and is
continuous for the smooth topologies. The restriction of `T x F` to the maximal
compact subgroup depends only on the restriction of `F` to it, independently of
`x`. Each map is a sum of continuous `U`-intertwiners `L i x`. For each `i` the
values of `L i x F` on the slice of `c` depend only on the values of `F` on
the slice of `c₀ i`, again independently of `x`. -/
def CuspidalQuotientStages : Prop :=
  ∀ {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {R : RealReductiveGroup 𝔸 G} (B P : ParabolicPair R)
    {U : Subgroup G} (c : JacquetCell U) (χ : U →* ℂˣ)
    (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup),
    GenericCell B P c χ → P.IsCuspidal → σ.IsUnitary →
    P.zeroLevi.IsIrreducibleDiscreteSeries σ →
    ∃ (P₀ : ParabolicPair R) (r : ℕ) (c₀ : Fin r → JacquetCell U)
      (δ : HilbertRepresentation.{v,b} P₀.zeroLeviSubgroup) (ξ : P₀.ComplexDual)
      (ι : P.ComplexDual →ₗ[ℂ] P₀.ComplexDual)
      (T : ∀ x : P.ComplexDual,
        P₀.normalizedInductionSmooth δ (ξ + ι x) →ₗ[ℂ] P.normalizedInductionSmooth σ x)
      (L : Fin r → ∀ x : P.ComplexDual,
        P₀.normalizedInductionSmooth δ (ξ + ι x) →ₗ[ℂ] P.normalizedInductionSmooth σ x),
      (∀ i, GenericCell B P₀ (c₀ i) χ) ∧ P₀.IsMinimal ∧ δ.IsUnitary ∧ δ.IsIrreducible ∧
      (∀ x (g : G) (F : P₀.normalizedInductionSmooth δ (ξ + ι x)),
        T x (Ind P₀ δ (ξ + ι x) g F) = Ind P σ x g (T x F)) ∧
      (∀ x, Function.Surjective (T x)) ∧
      (∀ x, Continuous[P₀.smoothInductionTopology δ (ξ + ι x), P.smoothInductionTopology σ x]
        (T x)) ∧
      (∀ x x' (F : P₀.normalizedInductionSmooth δ (ξ + ι x))
        (F' : P₀.normalizedInductionSmooth δ (ξ + ι x')),
        (∀ k ∈ R.maximalCompact, F.val k = F'.val k) →
          ∀ k ∈ R.maximalCompact, (T x F).val k = (T x' F').val k) ∧
      (∀ x F, T x F = ∑ i, L i x F) ∧
      (∀ i x (a : U) (F : P₀.normalizedInductionSmooth δ (ξ + ι x)),
        L i x (Ind P₀ δ (ξ + ι x) a F) = Ind P σ x a (L i x F)) ∧
      (∀ i x, Continuous[P₀.smoothInductionTopology δ (ξ + ι x), P.smoothInductionTopology σ x]
        (L i x)) ∧
      (∀ i x x' (F : P₀.normalizedInductionSmooth δ (ξ + ι x))
        (F' : P₀.normalizedInductionSmooth δ (ξ + ι x')),
        (∀ n : (c₀ i).domain, F.val (n.val⁻¹ * (c₀ i).long) = F'.val (n.val⁻¹ * (c₀ i).long)) →
          ∀ n : c.domain, (L i x F).val (n.val⁻¹ * c.long) = (L i x' F').val (n.val⁻¹ * c.long))

end Langlands.Endoscopy.GenericIntertwining.SmoothModel

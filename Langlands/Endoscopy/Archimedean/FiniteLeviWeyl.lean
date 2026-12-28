import Langlands.Endoscopy.Archimedean.EllipticParameter

/-! # Finiteness of the real Levi normalizer quotient -/

open Langlands.RealReductive

namespace Langlands.Endoscopy.Archimedean

universe d u w

/-- The cosets of a full Levi represented by elements normalizing that Levi. -/
def leviWeylSet {G : Type u} [Group G] (M : Subgroup G) : Set (G ⧸ M) :=
  {v | ∃ g : G, (g : G ⧸ M) = v ∧ ∀ x, MulAut.conj g x ∈ M ↔ x ∈ M}

/-- For an inner type group the real normalizer quotient of a full Levi is
finite, hence so is the stabilizer of any inducing representation. -/
def FiniteLeviWeylStatement : Prop :=
  ∀ {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {R : RealReductiveGroup 𝔸 G}, R.IsInnerType → ∀ P : ParabolicPair R,
    (leviWeylSet P.leviSubgroup).Finite ∧
    ∀ σ : HilbertRepresentation.{u,w} P.leviSubgroup,
      weylStabilizer P.leviSubgroup σ ⊆ leviWeylSet P.leviSubgroup ∧
      (weylStabilizer P.leviSubgroup σ).Finite

end Langlands.Endoscopy.Archimedean

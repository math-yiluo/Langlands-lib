import Langlands.Stabilization.Local.WeightedCharacters.Unramified

/-! # Independence of the decomposition in unramified descent -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Local.WeightedCharacters

open Filter

universe u v w x

/-- The leaf list records each occurrence of a weight. -/
def WeightTree.leaves {I : Type w} : WeightTree I → List I
  | .single i => [i]
  | .join a b => a.leaves ++ b.leaves

namespace UnramifiedSystem

variable {Z : Type} [CommGroup Z] {T : Subgroup Z}
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Λ : Type v} (S : UnramifiedSystem T E Λ)

/-- The Euclidean space `𝒜_M^L` of relative directions. -/
def relative (l : Λ) : Submodule ℝ E := S.aM ⊓ (S.a l)ᗮ

/-- The Levi index set admits joins, relative spaces respect joins, and the
listed pairs give exactly the direct sums in each relative space. -/
def FullPairs [SemilatticeSup Λ] : Prop :=
  (∀ i j, S.relative (i ⊔ j) = S.relative i ⊔ S.relative j) ∧
  ∀ l i j, (i, j) ∈ S.pairs l ↔ i ⊔ j = l ∧ Disjoint (S.relative i) (S.relative j)

end UnramifiedSystem

/-- Mœglin–Waldspurger X.4.1, pp. 1181–1182. Ordinary descent is commutative
and associative. Its value and, under the single-weight comparisons, the
endoscopic sum are independent of the chosen decomposition of a weight set. -/
def DecompositionStatement : Prop :=
  ∀ {Z : Type} [CommGroup Z] {T : Subgroup Z}
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Λ : Type v} [SemilatticeSup Λ] [Finite Λ] (S : UnramifiedSystem T E Λ), S.FullPairs →
    (∀ f g, S.ordinaryStep f g = S.ordinaryStep g f) ∧
    (∀ f g h, S.ordinaryStep (S.ordinaryStep f g) h = S.ordinaryStep f (S.ordinaryStep g h)) ∧
    ∀ {I : Type w} (a b : WeightTree I), a.leaves.Perm b.leaves →
      (∀ r, S.ordinary r a = S.ordinary r b) ∧
      (S.Compatible → ∀ {Ω : Type x} (F : Filter Ω)
        (r : Ω → I → Λ → ℂ) (s : Ω → I → S.StableValues),
        (∀ i l, (fun z => r z i l) =ᶠ[F] (fun z => S.transfer (s z i) l)) →
        (fun z => S.endoscopic (s z) a) =ᶠ[F] (fun z => S.endoscopic (s z) b))

end Langlands.Stabilization.Local.WeightedCharacters

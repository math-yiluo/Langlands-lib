import Langlands.Stabilization.Local.WeightedCharacters.Decomposition

/-! # Independence of stable unramified descent at a common translate -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Local.WeightedCharacters

open Langlands.Stabilization.Local.Weighted

universe u v w

namespace UnramifiedSystem

variable {Z : Type} [CommGroup Z] {T : Subgroup Z}
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Λ : Type v} (S : UnramifiedSystem T E Λ) (y : T)

/-- Full fixed centre of the datum represented by `y` at `l`. -/
def centreAt (l : Λ) : Subgroup Z := S.D l (QuotientGroup.mk y)

variable [FiniteDimensional ℝ E]

/-- Stable coefficient at the three data represented by `y`. -/
def stableFactorAt (l i j : Λ) : ℝ :=
  descentE (S.a l) S.aM (S.a i) (S.a j) (S.centreAt y l) (S.centreAt y i) (S.centreAt y j)

/-- Stable descent on the single family of data represented by `y`. -/
def stableProductAt (f g : Λ → ℂ) (l : Λ) : ℂ :=
  ∑ b : ↥(S.pairs l), (S.stableFactorAt y l b.val.1 b.val.2 : ℂ) * f b.val.1 * g b.val.2

end UnramifiedSystem

/-- Mœglin–Waldspurger X.4.1, p. 1181, formula (2). For a common translate
occurring throughout the Levi system, stable descent is independent of the
order and bracketing of the weights. The principal case uses `y = 1`. -/
def StableDecompositionStatement : Prop :=
  ∀ {Z : Type} [CommGroup Z] {T : Subgroup Z}
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Λ : Type v} [SemilatticeSup Λ] (S : UnramifiedSystem T E Λ), S.FullPairs →
    S.Compatible → ∀ y : T, (∀ l, QuotientGroup.mk y ∈ S.support l) →
    (∀ l p i j k, (p, k) ∈ S.pairs l → (i, j) ∈ S.pairs p →
      (S.centreAt y l).relIndex (S.centreAt y p ⊓ S.centreAt y k) *
        (S.centreAt y p).relIndex (S.centreAt y i ⊓ S.centreAt y j) =
      (S.centreAt y l).relIndex (S.centreAt y i ⊓ S.centreAt y j ⊓ S.centreAt y k)) ∧
    (∀ f g, S.stableProductAt y f g = S.stableProductAt y g f) ∧
    (∀ f g k, S.stableProductAt y (S.stableProductAt y f g) k =
      S.stableProductAt y f (S.stableProductAt y g k)) ∧
    ∀ {I : Type w} (a b : WeightTree I), a.leaves.Perm b.leaves →
      ∀ (s : I → S.StableValues) (l : Λ),
        S.stable s a l (QuotientGroup.mk y) = S.stable s b l (QuotientGroup.mk y)

end Langlands.Stabilization.Local.WeightedCharacters

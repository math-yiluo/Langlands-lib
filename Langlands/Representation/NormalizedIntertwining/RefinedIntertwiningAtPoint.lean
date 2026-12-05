import Langlands.Representation.NormalizedIntertwining.Normalized
import Langlands.Representation.Classification.LanglandsData
import Langlands.Representation.Parabolic.FlattenedProductInduction

/-!
# Refining the blocks of an intertwining operator

When an inducing block is itself a normalized parabolic product, refinements list
its factors consecutively. A permutation of outer blocks moves those lists whole.
This is the comparison used in Mœglin–Waldspurger (1989), §I.11, p. 641.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open CategoryTheory GeneralLinear Geometric HarmonicAnalysis

universe uF uV

/-- In the flattened list, move the outer blocks by `σ` and keep the order of the inner
blocks of each moved block. -/
def refinedPermutation {N : ℕ} (B : BlockShape N) (S : BlockRefinement B)
    (σ : Equiv.Perm (Fin B.length)) : Equiv.Perm (Fin (B.flatten S).length) :=
  let B' := permutedShape B σ
  let S' : BlockRefinement B' := fun i => S (σ⁻¹ i)
  let reindex := (Equiv.sigmaCongrLeft
    (β := fun i : Fin B.length => Fin (S i).length) σ.symm).symm
  let e := (B.flattenBlockEquiv S).symm.trans (reindex.trans (B'.flattenBlockEquiv S'))
  e.trans (finCongr (by simpa only [Fintype.card_fin] using (Fintype.card_congr e).symm))

/-- Pointwise compatibility with induction in stages for MW's normalized operator.
Replace each `π_i` by the normalized product of `δ_{i,j}[v_{i,j}]`. Holomorphy of
the flattened operator at `(s_i + v_{i,j})` implies holomorphy of the coarse
operator at `s`. At these points the values agree under intertwining equivalences
on the two induced representations. -/
def RefinedIntertwiningAtPointStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{uF} p)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    (N : ℕ) (B : BlockShape N) (π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B)
    (S : BlockRefinement B)
    (δ : ∀ i, Blocks.{uF, max uF uV} F.canonicalTopologicalData (S i))
    (v : ∀ i, Fin (S i).length → ℝ),
    (∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible) →
    (∀ i j, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (δ i j).representation ∧ (δ i j).IsAdmissible) →
    (∀ i, Nonempty (π i ≅ F.canonicalTopologicalData.twistedProductInduced (S i) (δ i) (v i))) →
    ∀ (σ : Equiv.Perm (Fin B.length)) (s : Fin B.length → ℂ),
    let T := F.canonicalTopologicalData
    let D := Parabolic.flattenedSmoothFamily F T B S δ
    let e := B.flattenBlockEquiv S
    let t : Fin (B.flatten S).length → ℂ := fun k =>
      let ij := e.symm k
      s ij.1 + (v ij.1 ij.2 : ℂ)
    let τ := refinedPermutation B S σ
    IsNormalizedHolomorphicAt F ψ ν τ D t →
      IsNormalizedHolomorphicAt F ψ ν σ π s ∧
      ∀ A A', IsNormalizedValue F ψ ν σ π s A → IsNormalizedValue F ψ ν τ D t A' →
        letI := T.topology
        ∃ sourceEquiv : (induced T B π s).representation.Equiv
            (induced T (B.flatten S) D t).representation,
          ∃ targetEquiv : (induced T (permutedShape B σ) (permutedBlocks σ π)
              (permutedParameter σ s)).representation.Equiv
            (induced T (permutedShape (B.flatten S) τ) (permutedBlocks τ D)
              (permutedParameter τ t)).representation,
            ∀ f, A' (sourceEquiv f) = targetEquiv (A f)

end Langlands.NormalizedIntertwining

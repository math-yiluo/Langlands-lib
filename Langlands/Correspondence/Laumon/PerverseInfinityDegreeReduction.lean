import Langlands.Correspondence.Laumon.InfinityMonodromyProperties
import Langlands.Correspondence.Laumon.FourierRankComparisons
import Langlands.Correspondence.Laumon.CurvePerverseLocalTerms

/-!
# Only degree `-1` contributes at `∞`: reduction to two comparisons

`PerverseInfinityDegreeReductionStatement` is the implication
`ClosedStalkVanishingStatement → InfinityMonodromyRankStatement → PerverseInfinityDegreeStatement`,
and `perverseInfinityDegree_of_inputs` proves it.

For a complex `K` on the affine line `A` with perverse Weil realization, the open complement `V`
of the finite support of `𝓗⁰` is nonempty and every `𝓗ⁿK` with `n ≠ -1` restricts to zero on
`V` (`exists_open_isZero_of_isCurvePerverse`, which uses `ClosedStalkVanishingStatement`). So
the generic stalk of `𝓗ⁿK` is zero (`isZero_genericStalk_of_isZero_restrict`), and by
`InfinityMonodromyRankStatement` the local monodromy `infinityMonodromy k ℓ K n` at `∞` has the
dimension of that generic stalk. This is the argument of Laumon 1987, (2.2.1) and the proof of
Lemme (2.2.1.1), p. 155.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

/-- **Reduction of `PerverseInfinityDegreeStatement`.** If closed points detect the vanishing of
cohomology sheaves (`ClosedStalkVanishingStatement`) and the local monodromy at `∞` has the
dimension of the generic stalk (`InfinityMonodromyRankStatement`), then for a complex on the
affine line with perverse Weil realization only the degree `-1` contributes at `∞`. -/
def PerverseInfinityDegreeReductionStatement : Prop :=
  ClosedStalkVanishingStatement.{u} → InfinityMonodromyRankStatement.{u} →
    PerverseInfinityDegreeStatement.{u}

/-- Proof of `PerverseInfinityDegreeReductionStatement`: for `n ≠ -1` the sheaf `𝓗ⁿK` vanishes
on a nonempty open of `A`, so its generic stalk is zero, and the local monodromy at `∞` has the
dimension of the generic stalk. -/
theorem perverseInfinityDegree_of_inputs : PerverseInfinityDegreeReductionStatement.{u} := by
  intro hvan hrank k _ _ ℓ _ _ K hK n hn
  have hSmooth' : SmoothOfRelativeDimension 1 (affineLine k ↘ Spec (.of k)) := by
    simpa using AffineSpace.smoothOfRelativeDimension_over PUnit.{u + 1} (Spec (.of k))
  have hSmooth : SmoothOfRelativeDimension 1 (fourierLine k).hom := hSmooth'
  obtain ⟨V, hVne, -, hV⟩ := exists_open_isZero_of_isCurvePerverse hvan hK
  have : Nonempty V := hVne.to_subtype
  rw [hrank k ℓ K n]
  have := ModuleCat.subsingleton_of_isZero (isZero_genericStalk_of_isZero_restrict V (hV n hn))
  exact Module.finrank_zero_of_subsingleton

end Langlands.Henniart.Laumon

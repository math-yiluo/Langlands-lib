import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.TameKummerReduction
import Langlands.Correspondence.Laumon.TamePowerSplit
import Langlands.Correspondence.Laumon.SplitCoverTrivial

/-!
# Geometric tame Kummer cofinality on the punctured line

Over an algebraically closed field `κ`, the Kummer covers `u ^ n = x` of `𝔾_m`, `n` prime to the
characteristic, are connected and tame at `0` and at `∞`, and every connected finite étale cover
of `𝔾_m` tame at both ends is one of them. This module proves
`GeometricTameKummerCofinalityStatement` by combining the reduction to split covers
(`geometricTameKummerCofinality_of_split`) with its two inputs: a cover tame at both ends becomes
split at both ends after a power pullback (`exists_isSplitCoverAt_gmPowPullback`, from
`exists_pow_forall_fiber_mem_range`), and a connected cover split at both ends is trivial
(`isIso_of_isSplitCoverAt`).
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.Henniart.Laumon

/-- **Tame covers split after a power pullback.** For an algebraically closed field `κ` and a
finite étale cover `E` of `𝔾_m` tame at `0` and at `∞`, there is `N ≥ 1` prime to the
characteristic such that the pullback of `E` along `y ↦ y ^ N` is split at `0` and at `∞`. -/
theorem exists_isSplitCoverAt_gmPowPullback (κ : Type u) [Field κ] [IsAlgClosed κ]
    (E : (gmOpen κ : Scheme.{u}).FiniteEtale) (h0 : IsTameCoverAt κ .zero E)
    (hinf : IsTameCoverAt κ .infinity E) :
    ∃ (N : ℕ) (_ : NeZero N) (_ : ¬ ringChar κ ∣ N),
      IsSplitCoverAt κ .zero (gmPowPullback κ N E) ∧
        IsSplitCoverAt κ .infinity (gmPowPullback κ N E) := by
  obtain ⟨N, hN0, hN, h⟩ := exists_pow_forall_fiber_mem_range κ E h0 hinf
  exact ⟨N, hN0, hN, isSplitCoverAt_gmPowPullback (h .zero (Or.inl rfl)),
    isSplitCoverAt_gmPowPullback (h .infinity (Or.inr rfl))⟩

/-- **Geometric tame Kummer cofinality** (Laumon 1987, Remarque (1.1.3.7) and Lemme (2.2.2.1);
Katz 1986, (1.3.2)). Over an algebraically closed field, the Kummer covers of `𝔾_m` of degree
prime to the characteristic are connected and tame at `0` and at `∞`, and every connected finite
étale cover of `𝔾_m` tame at `0` and at `∞` is isomorphic to one of them. -/
theorem geometricTameKummerCofinality : GeometricTameKummerCofinalityStatement.{u} :=
  geometricTameKummerCofinality_of_split
    (fun κ _ _ E h0 hinf ↦ exists_isSplitCoverAt_gmPowPullback κ E h0 hinf)
    (fun κ _ _ P hP h0 hinf ↦ isIso_of_isSplitCoverAt κ P hP h0 hinf)

end Langlands.Henniart.Laumon

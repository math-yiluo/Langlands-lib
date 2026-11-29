import Langlands.GroupScheme.Rational.TypeE8QuinticAnisotropicTwistReduction
import Langlands.GroupScheme.Rational.TypeE8QuinticTwistTorusVanishing
import Langlands.GroupScheme.Rational.SmallLieDimensionNormOneMap
import Langlands.GroupScheme.Rational.SmallSplitRankNormOneMap
import Mathlib.Algebra.Polynomial.SpecificDegree

/-!
# Quintic cocycles of type `E_8` over a field without extensions of degree at most four

Over a field `F` of characteristic zero without extensions of degree `2`, `3` or `4`, every
anisotropic twist of a quasi-split simply connected group of type `E_8` by a cocycle on a
Galois cover of degree `5` has a maximal torus which is anisotropic and split by the cover
(`typeE8QuinticAnisotropicTwistTorus_of_hasNoExtensionOfDegreeAtMostFour`). Hence the
vanishing of all such cocycles follows from the isotropic case and the vanishing for
type `A_4`: statement `TypeE8QuinticNoSmallExtensionStatement`, proved by
`typeE8QuinticNoSmallExtension`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Polynomial

namespace Langlands.GroupScheme

/-- A field without extensions of degree `2` or `3` contains the square roots and the cube
roots of its elements. -/
theorem HasNoExtensionOfDegreeAtMostFour.exists_pow_eq {F : Type u} [Field F]
    (hF : HasNoExtensionOfDegreeAtMostFour F) {n : ℕ} (hn2 : 2 ≤ n) (hn3 : n ≤ 3) (a : F) :
    ∃ c : F, c ^ n = a := by
  by_contra hcon
  let f : F[X] := X ^ n - C a
  have hdeg : f.natDegree = n := natDegree_X_pow_sub_C
  have hirr : Irreducible f := by
    apply irreducible_of_degree_le_three_of_not_isRoot
    · rw [hdeg, Finset.mem_Icc]
      omega
    · intro x hx
      apply hcon
      refine ⟨x, ?_⟩
      have h : x ^ n - a = 0 := by simpa [f, IsRoot.def] using hx
      exact sub_eq_zero.mp h
  have : Fact (Irreducible f) := ⟨hirr⟩
  have hf0 : f ≠ 0 := hirr.ne_zero
  let pb := AdjoinRoot.powerBasis hf0
  have : FiniteDimensional F (AdjoinRoot f) := pb.finite
  have hfin : Module.finrank F (AdjoinRoot f) = n := by
    rw [pb.finrank, AdjoinRoot.powerBasis_dim, hdeg]
  have h1 := hF (AdjoinRoot f) (by omega)
  omega

/-- Over a field of characteristic zero without extensions of degree `2`, `3` or `4`, an
anisotropic twist of a quasi-split simply connected group of type `E_8` by a cocycle on a
Galois cover of degree `5` has a maximal torus which is anisotropic and split by the
cover. -/
theorem typeE8QuinticAnisotropicTwistTorus_of_hasNoExtensionOfDegreeAtMostFour
    (F : Type u) [Field F] [CharZero F] (hF : HasNoExtensionOfDegreeAtMostFour F) :
    TypeE8QuinticAnisotropicTwistTorus F := by
  intro G _ _ d e hsc _ hCartan hqs L _ _ _ _ hdeg ξ H φ _ _ han
  let : Infinite F := Infinite.of_injective (Nat.cast : ℕ → F) Nat.cast_injective
  exact typeE8QuinticTwistMaximalTorusReduction F L hdeg
    (hF.exists_pow_eq (by norm_num) (by norm_num))
    (hF.exists_pow_eq (by norm_num) (by norm_num))
    (smallLieDimensionNormOneMap F L hdeg hF) (smallSplitRankNormOneMap F L hdeg hF)
    G d e hsc hqs hCartan H φ.toBaseChangeIso han

/-- Over a field `F` of characteristic zero without extensions of degree `2`, `3` or `4`
over which simply connected groups of type `A_4` have trivial cocycles, the vanishing of
quintic cocycles of quasi-split simply connected `E_8` whose twist is isotropic implies the
vanishing of all quintic cocycles of quasi-split simply connected `E_8`. -/
def TypeE8QuinticNoSmallExtensionStatement : Prop :=
  ∀ (F : Type u) [Field F] [CharZero F], HasNoExtensionOfDegreeAtMostFour F →
    TypeAFourCocycleVanishing F → TypeE8QuinticIsotropicTwistVanishing F →
      TypeE8QuinticCocycleVanishing F

theorem typeE8QuinticNoSmallExtension : TypeE8QuinticNoSmallExtensionStatement.{u} :=
  fun F _ _ hF hA hiso => typeE8QuinticCocycleVanishing_of_twistCases F hA hiso
    (typeE8QuinticAnisotropicTwistTorus_of_hasNoExtensionOfDegreeAtMostFour F hF)

end Langlands.GroupScheme

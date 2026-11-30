import Langlands.GroupScheme.Rational.NumberFieldTotallyComplexTypeE8Reduction
import Langlands.GroupScheme.Rational.NumberFieldTotallyComplexTypeE8QuinticIsotropicReduction
import Langlands.GroupScheme.Rational.NumberFieldTotallyComplexTypeE8CyclicReduction
import Langlands.GroupScheme.Rational.NumberFieldTorusCyclotomicSplittingProof
import Langlands.GroupScheme.Rational.TypeE8MaximalTorusCocycleOrderProof

/-!
# Reduction of the vanishing theorem for type `E_8` to isotropy and centralizer inputs

Over totally complex number fields, the triviality of all cocycles of quasi-split simply
connected groups of type `E_8` on finite Galois field covers
(`NumberFieldTotallyComplexQuasiSplitTypeE8Statement`) follows from four propositions: the
reduction of an isotropic inner twist to the centralizer of a split line, the isotropy of
the twists by cocycles on Galois covers of degree `2` and of degree `3`, and the vanishing of
cocycles of centralizers of split lines. This is the statement
`NumberFieldTotallyComplexQuasiSplitTypeE8IsotropyReductionStatement`, proved by
`numberFieldTotallyComplexQuasiSplitTypeE8_of_isotropyInputs`. The four propositions are not
proved here.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false in
/-- Over totally complex number fields, a cocycle of a quasi-split simply connected group of
type `E_8` on a finite Galois field cover is trivial as soon as its twist contains a closed
copy of `𝔾_m`, provided that isotropic inner twists reduce to centralizers of split lines and
that the cocycles of these centralizers vanish: after refining the cover and twisting by a
cochain, the cocycle takes its values in the centralizer of a closed copy of `𝔾_m` in the
group. -/
theorem numberFieldTotallyComplexTypeE8IsotropicTwistVanishing_of_splitLine
    (hline : IsotropicTwistSplitLineReductionStatement.{u})
    (hcent : NumberFieldTotallyComplexTypeE8SplitLineCentralizerVanishingStatement.{u}) :
    NumberFieldTotallyComplexTypeE8IsotropicTwistVanishingStatement.{u} := by
  intro K _ _ _ G _ _ d e hsc habs hCartan hqs L _ _ _ _ ξ H φ hH hφ ⟨μ, hμ⟩
  obtain ⟨M, _, _, _, _, _, _, g, ν, hν, hmem⟩ := hline K G hqs L ξ H φ hH hφ μ hμ
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  obtain ⟨C, j, hj, hCsm, hrep⟩ := torusCentralizer_hasSmoothClosedRepresentative ν
    ⟨isSplitTorus_gm, hν⟩ hqs.isConnectedReductive.smooth
  let : Mono j.hom.hom := hrep.1
  have hfac : ∀ {Z : Over (Spec (CommRingCat.of K))} (a b : Z ⟶ GaloisCocycle.cover K M),
      ∃ k : Z ⟶ C.X, k ≫ j.hom.hom =
        ((ξ.refine (GaloisCocycle.coverMap K L M)).twist g).toFun a b := by
    intro Z a b
    have h := hmem a b
    rw [← hrep.2] at h
    exact SubgroupFunctor.mem_range.1 h
  have hlift := hcent K G d e hsc habs hCartan hqs ν hν C j hj hCsm hrep M
    (((ξ.refine (GaloisCocycle.coverMap K L M)).twist g).lift j hfac)
  let : FiniteDimensional L M := Module.Finite.of_restrictScalars_finite K L M
  let : IsGalois L M := IsGalois.tower_top_of_isGalois K L M
  exact GaloisCocycle.isTrivial_of_refine K L M ξ hlift.of_lift.of_twist

/-- The reduction of isotropic inner twists to centralizers of split lines, the isotropy of
the twists of quasi-split simply connected groups of type `E_8` over totally complex number
fields by cocycles on Galois covers of degree `2` and of degree `3`, and the vanishing of the
cocycles of centralizers of split lines in such groups together imply that every cocycle of
such a group on a finite Galois field cover is trivial. -/
def NumberFieldTotallyComplexQuasiSplitTypeE8IsotropyReductionStatement : Prop :=
  IsotropicTwistSplitLineReductionStatement.{u} →
    NumberFieldTotallyComplexTypeE8QuadraticTwistIsotropyStatement.{u} →
    NumberFieldTotallyComplexTypeE8CubicTwistIsotropyStatement.{u} →
    NumberFieldTotallyComplexTypeE8SplitLineCentralizerVanishingStatement.{u} →
    NumberFieldTotallyComplexQuasiSplitTypeE8Statement.{u}

/-- Proof of `NumberFieldTotallyComplexQuasiSplitTypeE8IsotropyReductionStatement`: the four
inputs give the cases of degree `2` and `3` and the vanishing for isotropic twists; these give
the case of degree `5`; and the cases of degree `2`, `3` and `5` give all finite Galois covers.
For the last step, a cocycle of the group is reduced to a cocycle of a maximal torus `T`; the
`60`-th power of that torus cocycle is a trivial cocycle of `T`, so it becomes trivial as a
cocycle of `T` after base change to a field containing a primitive `N`-th root of unity, with
the prime factors of `N` among `2`, `3`, `5`; and the cyclotomic extension is a tower of cyclic
steps of degree `2`, `3` and `5`, along which the image of the torus cocycle in the group
descends as a trivial cocycle. -/
theorem numberFieldTotallyComplexQuasiSplitTypeE8_of_isotropyInputs :
    NumberFieldTotallyComplexQuasiSplitTypeE8IsotropyReductionStatement.{u} :=
  fun hline hquad hcubic hcent =>
    have h23 := numberFieldTotallyComplexTypeE8QuadraticCubic_of_inputs hline hquad hcubic hcent
    numberFieldTotallyComplexQuasiSplitTypeE8_of_inputs typeE8MaximalTorusCocycleOrder
      numberFieldTorusCocycleCyclotomicSplitting h23
      (numberFieldTotallyComplexTypeE8Quintic_of_isotropicTwistVanishing h23
        (numberFieldTotallyComplexTypeE8IsotropicTwistVanishing_of_splitLine hline hcent))

end Langlands.GroupScheme

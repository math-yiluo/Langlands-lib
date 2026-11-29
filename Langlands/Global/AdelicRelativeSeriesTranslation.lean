import Langlands.Global.AdelicRelativeEisensteinShifts
import Langlands.Global.AdelicNestedSplitParameterRestriction

/-! # Translation polynomials of relative Eisenstein sums -/

noncomputable section

open CategoryTheory AlgebraicGeometry Polynomial
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global.StandardParabolicFamily.NestedLeviParabolic

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {fam : StandardParabolicFamily F G} {L J : StandardIndex F G fam.i fam.ν}
  (t : NestedLeviParabolic fam L J)

local notation "Fun" => AdelicGroupPoints F G → ℂ
local notation "Γ" => parabolicQuotientSubgroup F (fam.p L) (fam.iU L) (fam.l L)

attribute [local instance] positiveSplitComponentCommGroup

/-- A relative Eisenstein sum of a function with a finite polynomial orbit decomposition
is annihilated by the translation polynomial of the restricted labels. -/
def RelativeSeriesTranslationStatement (hLJ : L ≤ J) {Index : Type*} [Fintype Index] : Prop :=
  ∀ (lam : Index → ComplexCharacterParameter F (fam.P L)) (d : Index → ℕ)
    (c : Index → Fun) (f : Fun),
    IsLeftInvariantUnder F G Γ f →
    t.HasSummableRelativeSeries f →
    f = ∑ i, c i →
    (∀ i, fam.HasPolynomialOrbit L (lam i) (d i) (c i)) →
    ∀ a : fam.positiveSplitComponent J,
      IsTranslationPolynomialSolution (map F (fam.P J) G (fam.p J) a.val)
        (∏ i, (X - C (parameterPower F (fam.P J) (fam.nestedSplitParameter hLJ (lam i)) a.val)) ^
          (d i + 1)) (t.relativeEisensteinSeries f)

/-- Relative summation intertwines split translation. Evaluating the product of the
annihilators in the group algebra gives the polynomial in one actual adelic translation. -/
theorem relativeSeriesTranslation (hLJ : L ≤ J) {Index : Type*} [Fintype Index] :
    t.RelativeSeriesTranslationStatement hLJ (Index := Index) := by
  classical
  intro lam d c f hinv hsum heq horbit a
  have h := t.relativeEisensteinSeries_shift_finsetSum hLJ Finset.univ lam d (fun _ => a)
    c hinv hsum heq (fun i _ => horbit i)
  rw [isTranslationPolynomialSolution_iff_aeval, ← fam.map_splitLift hLJ a,
    ← fam.shiftAlgHom_of_eq_leftFunctions hLJ a, aeval_algHom_apply]
  simpa only [map_prod, map_pow, map_sub, aeval_X, aeval_C,
    fam.parameterPower_nestedSplitParameter hLJ] using h

end Langlands.Global.StandardParabolicFamily.NestedLeviParabolic

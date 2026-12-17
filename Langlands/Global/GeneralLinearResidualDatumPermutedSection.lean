import Langlands.Global.GeneralLinearResidualDatumOuterClearing
import Langlands.Global.GeneralLinearResidualDatumIntervalDescent

/-! # Adjacent clearing on permuted cuspidal sections -/
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4096
set_option maxHeartbeats 3500000
namespace Langlands.Global.GeneralLinearResidual.DatumGramContour
open GroupScheme GroupScheme.GeneralLinear AdelicGroupPoints GeneralLinearGroupPoints
open Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation
open Langlands.Automorphic.GroupSchemeFunctions
open CuspidalPairPoles (IsTrivialOnSplitCentre)
open CuspidalPairEisenstein (dualRealization IsSection)
attribute [local instance] discreteHeckeGeneralLinearIsAffine discreteHeckeGeneralLinearLocallyOfFiniteType
variable {F : Type} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] {a b : ℕ}
    (d : Fin b → ℕ) (hd : ∑ i, (d i + 1) = a + 1) (hb : 0 < b)
    (S : ∀ i, CuspidalOperatorRealization F (d i)) (φ : AdelicGL F (a + 1) → ℂ)

include hd in
theorem permutedSum (w : Equiv.Perm (Fin b)) : ∑ i, (d (w.symm i) + 1) = a + 1 :=
  (Equiv.sum_comp w.symm (fun i => d i + 1)).trans hd

/-- On a sufficiently separated chamber for each permutation the outputs span
sections induced from the permuted tuple of cuspidal realizations. -/
def HasPermutedSections : Prop :=
  ∀ w : Equiv.Perm (Fin b), ∃ A : ℝ, ∀ v ∈ permutationSpan d hd hb φ w A,
    IsCuspidalDatumSection (fun i => d (w.symm i)) (permutedSum d hd w)
      (fun i => S (w.symm i)) (v ∘ (adelicHomeomorph F (a + 1)).symm)

variable {d hd hb S φ}

/-- At a length-increasing step it suffices to clear two-block sections for
pairs of source indices in their original order. -/
theorem HasAdjacentClearing.of_permutedSections (H : HasPermutedSections d hd hb S φ)
    (hS : ∀ i, IsTrivialOnSplitCentre (S i))
    (hpair : ∀ i j : Fin b, i < j → ∀ ψ, IsSection (S i) (dualRealization (S j)) ψ →
      HasBlockSwapPointClearing (S i) (dualRealization (S j)) ψ) :
    HasAdjacentClearing d hd hb φ (sourceLabels S) := by
  rintro w ⟨l, hl⟩ j hij hw
  have h : l + 1 < b := hij.symm ▸ j.isLt
  have hj : j = ⟨l + 1, h⟩ := Fin.ext hij.symm
  subst j
  obtain ⟨A, hA⟩ := H w
  refine ⟨A, fun v hv p => ?_⟩
  let T := fun i => S (w.symm i)
  let f := v ∘ (adelicHomeomorph F (a + 1)).symm
  have ho : HasOuterClearing (permutedSum d hd w) l h T f := by
    intro M h₀ h₁ k
    exact hpair _ _ hw _ (adjacentOuterSection_isSection (permutedSum d hd w) l h M h₀ h₁ k
      (T := T) (φ := f) (hA v hv))
  have he : f ∘ adelicHomeomorph F (a + 1) = v := by
    funext x
    exact congrArg v ((adelicHomeomorph F (a + 1)).symm_apply_apply x)
  have ha := HasOuterClearing.adjacent (permutedSum d hd w) l h ho
    (fun i => hS (w.symm i)) (hA v hv) p
  rw [he] at ha
  exact ha

end Langlands.Global.GeneralLinearResidual.DatumGramContour

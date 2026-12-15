import Langlands.Endoscopy.Parameter.TensorParity
import Langlands.Endoscopy.Parameter.GammaProduct

/-! # The pairwise gamma factors in Proposition 4.5.2 -/

noncomputable section
namespace Langlands.Endoscopy.Parameter
open LocalKind Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.Endoscopy.LocalFactor

universe u v
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F} {N m n : ℕ}

namespace QuadraticWeilLift
variable (s : QuadraticWeilLift F E)
  (A : ARep nonarchimedean (weilSubgroup F E) m)
  (B : ARep nonarchimedean (weilSubgroup F E) n)
  (ψ : AdditiveCharacter F E) (μ : HaarMeasure F E)

/-- The numerator uses the Arthur inflation of the diagonal restriction. -/
def pairNumerator : LRep nonarchimedean (weilSubgroup F E) (m*n) :=
  associatedArtinRep (s.conjugateTensor (diagonalA A) (diagonalA B))

/-- The denominator uses interchange of Deligne and Arthur. -/
def pairDenominator : LRep nonarchimedean (weilSubgroup F E) (m*n) :=
  associatedArtinRep (s.conjugateTensor (swapRep A) (swapRep B))

theorem pair_lambda : artinLambda F E (s.pairNumerator A B) =
    artinLambda F E (s.pairDenominator A B) := rfl

def pairRatio (z : ℂ) : ℂ :=
  normalizedGamma.{u,v} F E (s.pairNumerator A B) ψ μ z /
    normalizedGamma.{u,v} F E (s.pairDenominator A B) ψ μ z

def pairExponent : ℤ := artinOrder.{u,v} F E (s.pairNumerator A B) -
  artinOrder.{u,v} F E (s.pairDenominator A B)

theorem pairRatio_order
    (hM : ParityMatrixStatement.{u})
    {a b : ℂ} (hA : HasParity s.aData A.val a) (hB : HasParity s.aData B.val b) :
    ExtendsAtZero (s.pairRatio.{u,v} A B ψ μ) ((-1 : ℂ) ^ s.pairExponent.{u,v} A B) := by
  have hn := s.conjugateTensor_hasParity _ _ (s.diagonalA_hasParity A hA) (s.diagonalA_hasParity B hB) hM
  have hd := s.conjugateTensor_hasParity _ _ (s.swap_hasParity A hA) (s.swap_hasParity B hB) hM
  obtain ⟨X⟩ := (invariantPairing_iff.{u,v} s.weilData (s.pairNumerator A B)).mp
    (s.associated_invariant _ hn)
  obtain ⟨Y⟩ := (invariantPairing_iff.{u,v} s.weilData (s.pairDenominator A B)).mp
    (s.associated_invariant _ hd)
  exact normalizedGamma_order F E (s.pairNumerator A B) ψ μ wdCorrectionSubquotient gammaSign s.action s.norm_action
    (s.pairDenominator A B) X Y 1
    (fun w => by rw [one_mul,mul_one,s.pair_lambda])

/-- The product over pairs of summands has a continued value determined by L-orders. -/
theorem pairProduct_order
    (hM : ParityMatrixStatement.{u})
    {t : ℕ} {d : Fin t → ℕ} (X : ∀ i, ARep nonarchimedean (weilSubgroup F E) (d i))
    {a : ℂ} (h : ∀ i, HasParity s.aData (X i).val a) :
    ExtendsAtZero (fun z => ∏ i, ∏ j ∈ Finset.Ioi i, s.pairRatio.{u,v} (X i) (X j) ψ μ z)
      ((-1 : ℂ) ^ (∑ i, ∑ j ∈ Finset.Ioi i, s.pairExponent.{u,v} (X i) (X j))) := by
  apply ExtendsAtZero.sign_prod Finset.univ (f := fun i z =>
    ∏ j ∈ Finset.Ioi i, s.pairRatio.{u,v} (X i) (X j) ψ μ z)
  intro i _
  apply ExtendsAtZero.sign_prod (Finset.Ioi i) (f := fun j =>
    s.pairRatio.{u,v} (X i) (X j) ψ μ)
  exact fun j _ => s.pairRatio_order (X i) (X j) ψ μ hM (h i) (h j)

end QuadraticWeilLift
end Langlands.Endoscopy.Parameter

import Langlands.Endoscopy.SimultaneousTransfer.ParabolicIntegral
import Langlands.Endoscopy.Weighted.UnitEvaluation
import Langlands.Endoscopy.Weighted.WeightedShift

/-! # The parabolic constant term of the twisted unit and weighted descent -/

noncomputable section
open MeasureTheory Langlands.HarmonicAnalysis Langlands.Endoscopy.SimultaneousTransfer

namespace Langlands.Endoscopy.Weighted.Unramified

universe u v
variable {A B : Tests.{u,v}}

/-- A parabolic chart compatible with two hyperspecial cosets. The Levi
projection on the parabolic subgroup respects the compact open subgroup. -/
structure UnitChart (R : Ordinary A) (T : Ordinary B) [TopologicalSpace R.X]
    [TopologicalSpace T.X] where
  P : ParabolicChart R.space T.space
  compact : P.K = R.measure.K
  origin : P.j T.point ∈ R.coset
  intersection : ∀ m, P.i m ∈ R.measure.K ↔ m ∈ T.measure.K
  projection : ∀ m (u : P.U), P.i m * u.val ∈ R.measure.K → P.i m ∈ R.measure.K
  iwasawa : P.Iwasawa R.measure.μ T.measure.μ
  [finiteU : SFinite P.du]
  [finiteK : SFinite P.dk]

attribute [instance] UnitChart.finiteU UnitChart.finiteK

/-- The product volume is forced by the two normalized Haar measures.
The relative modulus is trivial throughout the twisted compact coset. -/
def ParabolicVolumeStatement : Prop :=
  ∀ (A B : Tests.{u,v}) (R : Ordinary A) (T : Ordinary B)
    [TopologicalSpace R.X] [TopologicalSpace T.X] [SecondCountableTopology R.G]
    (Q : UnitChart R T),
    Q.P.du (Subtype.val ⁻¹' (R.measure.K : Set R.G)) * Q.P.dk Set.univ = 1 ∧
    (∀ y ∈ T.coset, Q.P.root y = 1) ∧
    ∀ (y : T.X) (z : Q.P.U × Q.P.K),
      R.space.conj z.2.val (R.space.right (Q.P.j y) z.1.val) ∈ R.coset ↔
        y ∈ T.coset ∧ z.1.val ∈ R.measure.K

/-- Every chart in these coordinates sends the same unit test to the
unit of its Levi by normalized parabolic integration. -/
def ParabolicUnitStatement : Prop :=
  ∀ (A : Tests.{u,v}) (R : Ordinary A) [TopologicalSpace R.X] [T2Space R.G]
    [SecondCountableTopology R.G], R.space.IsTopological →
    ∃ f : SchwartzBruhat R.X, f.val = (R.coset.indicator fun _ => 1) ∧
      ∀ (B : Tests.{u,v}) (T : Ordinary B) [TopologicalSpace T.X]
        (Q : UnitChart R T) (ω : R.G →* ℂˣ), (∀ k ∈ R.measure.K, ω k = 1) →
        Q.P.constant ω f = (T.coset.indicator fun _ => 1)

variable {I : Type} [Fintype I] {S : Finset (I → ℤ)}

/-- The usual descent formula with parabolic test integrals on orbital
representatives. The test may be arbitrary and need not be invariant. -/
def WeightedDescent.ParabolicRows (D : WeightedDescent A S) : Prop :=
  ∀ h l, let R := D.inducedForm h l
         let T := fun j => D.form (D.diagram.partner h l j)
         ∃ (_ : TopologicalSpace R.X) (_ : T2Space R.G) (_ : SecondCountableTopology R.G)
           (_ : ∀ j, TopologicalSpace (T j).X) (_ : R.space.IsTopological)
           (Q : ∀ j, UnitChart R (T j)) (ω : R.G →* ℂˣ),
           (∀ k ∈ R.measure.K, ω k = 1) ∧
           ∀ γ ∈ D.generators, ∀ f : SchwartzBruhat R.X,
             R.J R.measure.μ f.val (D.induce (D.diagram.larger h l) γ) =
               ∑ j : D.diagram.Partner h l, (D.diagram.d h l j : ℂ) *
                 (T j).J (T j).measure.μ ((Q j).P.constant ω f) γ

/-- Specialization to the unit and extension to the geometric span. -/
def UnitDescentStatement : Prop :=
  ∀ (I : Type) [Fintype I] (S : Finset (I → ℤ)) (A : Tests.{u,v})
    (D : WeightedDescent A S), D.ParabolicRows → D.Descends

def UnitParabolicStatement : Prop :=
  ParabolicVolumeStatement.{u,v} ∧ ParabolicUnitStatement.{u,v} ∧ UnitDescentStatement.{u,v}

end Langlands.Endoscopy.Weighted.Unramified

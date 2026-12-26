import Langlands.Ngo.CompletedCosetMass
import Langlands.Ngo.CompletedWeightedMassProof
import Langlands.Ngo.Counting.LieCosetActionProof

/-! # The mass comparison for the model Lie cosets -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory Topology MulAction
open Langlands.GroupScheme Langlands.GroupScheme.Lie
open Langlands.GroupScheme.GaloisPointComparison Langlands.GroupScheme.GaloisCocycle
open Langlands.GroupScheme.ActionStabilizer Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Ngo
open Nonstandard Nonstandard.ReductiveLieOrbit Endoscopy.LocalDuality
open Counting TwistedCoset GroupoidCardinality Endoscopy.StableOrbit
open LocalGalois.Separable LocalGalois.Separable.UnramifiedCompletion BaseChange.Unitary
open GroupTheory

open Endoscopy.Weighted Endoscopy.TwistedConjugacy
universe u

attribute [local instance] fieldL algebraL galoisL closedL topL ringL t2L RelativeVector.affine

set_option maxHeartbeats 1200000 in
/-- Use the action on the actual coset locus and its identity presentation. -/
theorem completedCosetMass : CompletedCosetMassStatement.{u} := by
  intro k _ _ _ _ Fr hFr L ρ
  have mass := completedWeightedMass.{u,u} k Fr hFr
  let hρ := mass.choose
  refine ⟨hρ, ?_⟩
  intro J _ _ hJ d 𝓙 _ _ _ _ H σ U y c s Y V hk X
  have act := (lieCosetAction k L ρ hρ d.model d.integralLie d.lie).2 d.point J d.centralizer 𝓙
    (by with_reducible_and_instances exact hk)
  let a : MulAction (PicardPoints 𝓙 L) X := by with_reducible_and_instances exact act.choose
  let τ : X ≃ X := by with_reducible_and_instances exact act.choose_spec.choose
  have ha := act.choose_spec.choose_spec
  have hm := mass.choose_spec J hJ d 𝓙
  have : IsSepClosure k d.L := ⟨d.closedL, inferInstance⟩
  refine ⟨a, τ, by with_reducible_and_instances exact ha.1,
    by with_reducible_and_instances exact ha.2.1, by with_reducible_and_instances exact ha.2.2,
    by with_reducible_and_instances exact hm.choose, ⟨IsSepClosure.equiv k d.L (SeparableClosure k)⟩, ?_⟩
  intro e
  have hr := hm.choose_spec e
  refine ⟨hr.choose, by with_reducible_and_instances exact hr.choose_spec.1,
    by with_reducible_and_instances exact hr.choose_spec.2.1, ?_⟩
  intro finite
  have test := (lieIntegralTest_spec k L d.model d.integralLie d.lie).2
  have hm' := hr.choose_spec.2.2 V (by with_reducible_and_instances exact test.1)
    (by with_reducible_and_instances exact test.2)
  have count := @hm' X a τ (by with_reducible_and_instances exact ha.1)
    (by with_reducible_and_instances exact finite) (Equiv.refl X)
    (by simp only [Equiv.refl_apply]; with_reducible_and_instances exact ha.2.1)
    (by simp only [Equiv.refl_apply]; with_reducible_and_instances exact ha.2.2)
  with_reducible_and_instances exact count

end Langlands.Ngo

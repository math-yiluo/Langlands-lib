import Langlands.Ngo.RegularCentralizerTwist
import Langlands.Ngo.RegularCentralizerComparisonReduction
import Langlands.GroupScheme.TorsorTwistProof
import Langlands.GroupScheme.SectionTorsorTwistReduction

/-! # Application of the balanced product to the adjoint action -/

universe u

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme
open Langlands.GroupScheme.ActionStabilizer
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo

theorem regularCentralizerTwist_of_inputs (comparison : RegularCentralizerComparisonStatement.{u})
    (twist : FppfTorsor.TwistedTorsorStatement.{u}) :
    RegularCentralizerTwistStatement.{u} := by
  intro k _ G _ p hc χ hχ ε hε
  let b := Lie.adjointAction G
  have hb : Lie.RepresentsAdjoint G b := (Lie.vectorActions G).adjoint_spec
  obtain ⟨_, hcomm, _, _, ⟨f, hf, _⟩, heq⟩ := comparison k G p hc b hb χ hχ ε hε
  have : IsSeparated (Lie.vectorScheme G).hom := by
    unfold Lie.vectorScheme
    infer_instance
  have : IsAffineHom (fibreGroup b ε).X.hom :=
    isAffineHom_isStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback (stabilizerGroup b).X.hom ε.left) (isAffineHom_stabilizerGroup b)
  have : IsCommMonObj (fibreGroup b ε).X := hcomm
  refine ⟨f, hf, ?_⟩
  intro T c Q A ha
  exact sectionTorsorTwist_of_twist twist (b := b) χ ε f (heq f hf) c Q A ha

theorem regularCentralizerTwist : RegularCentralizerTwistStatement.{u} :=
  regularCentralizerTwist_of_inputs regularCentralizerComparison FppfTorsor.twistedTorsorStatement

end Langlands.Ngo

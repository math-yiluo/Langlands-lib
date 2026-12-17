import Langlands.Ngo.RegularCentralizerDilation
import Langlands.Ngo.RegularCentralizerComparisonReduction
import Langlands.Ngo.CharacteristicDilationReduction
import Langlands.Ngo.CharacteristicDilation
import Langlands.Ngo.RegularCentralizerComparison
import Langlands.Ngo.LieOrbitDominance
import Langlands.GroupScheme.SectionScalingProof
import Langlands.GroupScheme.SmoothProducts

/-! # Lifting dilation along the regular centralizer comparison -/

universe u

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme
open Langlands.GroupScheme.ActionStabilizer

namespace Langlands.Ngo

/-- A smooth orbit map, equivariance of the characteristic map and the
regular centralizer comparison suffice for the unique lift of dilation. -/
theorem regularCentralizerDilation_of_inputs (ho : RegularOrbitStatement.{u})
    (hd : CharacteristicDilationStatement.{u}) (hc : RegularCentralizerComparisonStatement.{u}) :
    RegularCentralizerDilationStatement.{u} := by
  intro k _ G _ p hgood χ hχ ε hε δ
  let b := Lie.adjointAction G
  have hb : Lie.RepresentsAdjoint G b := (Lie.vectorActions G).adjoint_spec
  obtain ⟨hsm, _, _, _, ⟨f, hf, hu⟩, he⟩ := hc k G p hgood b hb χ hχ ε hε
  have h := (ho k G p hgood b hb χ hχ ε hε).2
  obtain ⟨hqc, hdom⟩ := lieSectionOrbit_properties p b χ ε h.smooth
  have : Smooth (Gm (Spec (CommRingCat.of k))).toGrp.X.hom := smooth_gm _
  have : Smooth (fibreGroup b ε).X.hom := hsm
  refine ⟨f, ⟨hf, ?_⟩, fun g hg => hu g hg.1⟩
  exact sectionScaling b χ ε (lieRegular p b) (hχ.adjoint_hom b hb) hε.1 h.1 f hf (he f hf)
    (Lie.dilationAction G) δ.baseAction
    (fun t g x => (Lie.adjointAction_dilationAction_commute G g t x).symm)
    (hd k G p hgood χ hχ (Lie.dilationAction G) (Lie.vectorActions G).dilation_spec δ)

theorem regularCentralizerDilation : RegularCentralizerDilationStatement.{u} :=
  regularCentralizerDilation_of_inputs regularOrbit characteristicDilation regularCentralizerComparison

end Langlands.Ngo

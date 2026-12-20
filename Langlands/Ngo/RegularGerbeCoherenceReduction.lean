import Langlands.Ngo.RegularGerbeCoherence
import Langlands.Ngo.RegularOrbitProof
import Langlands.Ngo.LieRegularProof
import Langlands.GroupScheme.TorsorTwistProof
import Langlands.Ngo.RegularOrbit
import Langlands.GroupScheme.SectionGerbeCoherenceReduction

/-! # Pullback compatibility of the Kostant neutralization -/

universe u

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme
open Langlands.GroupScheme.ActionStabilizer Langlands.GroupScheme.SchemeAction

namespace Langlands.Ngo

theorem regularGerbeCoherence_of_inputs (ho : RegularOrbitStatement.{u})
    (hr : LieRegularStatement.{u}) (twist : FppfTorsor.TwistedTorsorStatement.{u}) :
    RegularGerbeCoherenceStatement.{u} := by
  intro k _ G _ p hc b hb χ hχ ε hε
  have : Smooth G.X.hom := p.isConnectedReductive.smooth
  have : IsSeparated (Lie.vectorScheme G).hom := by
    unfold Lie.vectorScheme
    infer_instance
  let U := lieRegular p b
  have : IsOpenImmersion (openSubschemeι U).left := inferInstanceAs (IsOpenImmersion U.ι)
  have hU := (hr k G p hc b hb).2.1
  have horb := (ho k G p hc b hb χ hχ ε hε).2
  have he := horb.range_section
  obtain ⟨htop, hs, hsur⟩ := horb
  refine ⟨hU, he, ?_⟩
  let := b.onInvariantOpen hU
  exact sectionGerbeCoherence_of_twist twist b χ ε (openSubschemeι U) (liftToOpen U ε he)
    (liftToOpen U (sectionOrbit b ε) htop) (fun g x => b.onInvariantOpen_act_comp hU g x)
    (hχ.adjoint_hom b hb) hε.1 (liftToOpen_comp U ε he)
    (liftToOpen_comp U (sectionOrbit b ε) htop)

theorem regularGerbeCoherence : RegularGerbeCoherenceStatement.{u} :=
  regularGerbeCoherence_of_inputs regularOrbit lieRegularStatement FppfTorsor.twistedTorsorStatement

end Langlands.Ngo

import Langlands.Ngo.Local.AffineSpringerOrbit
import Langlands.GroupScheme.OrbitFrameTorsorProof
import Langlands.Ngo.RegularCentralizerComparisonReduction
import Langlands.Ngo.RegularOrbitProof

/-! # The local Picard orbit through the Kostant section -/

universe u

namespace Langlands.Ngo.Local

theorem affineSpringerOrbit : AffineSpringerOrbitStatement.{u} := by
  intro k _ G _ p hc b hb χ hχ ε hε
  let c := SpringerComparison.ofComparison p b χ ε regularCentralizerComparison hc hb hχ hε
  have h := (regularOrbit k G p hc b hb χ hχ ε hε).2
  have H : GroupScheme.FppfTorsor.OrbitFrameTorsorStatement.{u} :=
    GroupScheme.FppfTorsor.orbitFrameTorsor.{u}
  refine ⟨c, ?_⟩
  intro kv _ _ a
  refine ⟨c.regularOrbitIso a h H, ?_⟩
  intro A
  exact ⟨c.regularOrbitIso_mul a h H, c.regularAction_transitive a h H A⟩

end Langlands.Ngo.Local

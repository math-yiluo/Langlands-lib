import Langlands.Geometry.Building.TorusFiltration.MoyPrasadStatements
import Langlands.GroupScheme.IntegralModel.CongruenceModelLieLatticeProof

/-! # The Lie filtration of the minimal congruent torus models -/

noncomputable section

universe u

open Langlands.GroupScheme

namespace Langlands.Geometry.Building

/- The tower instance of the generic Lie algebra is tried first, as in the statement: the
search through the intermediate-field instances of `inertiaFixedField F` does not terminate
in time. -/
attribute [local instance high] GenericLie.instIsScalarTower

/-- The Lie filtration `t(K)_r` of a `K`-torus is antitone, consists of lattices, and
satisfies `𝔪 • t(K)_r = t(K)_{r+1}` for every `r ≥ 0` (KP Propositions B.10.15–B.10.16,
Lemma A.5.13(4)). -/
theorem minimalCongruentLieFiltration : MinimalCongruentLieFiltrationStatement.{u} := by
  intro F _ _ _ _ T _ hT
  refine ⟨minimalCongruentLie_antitone F T hT, minimalCongruentLie_isLattice F T hT, fun r => ?_⟩
  simpa only [pow_one, Nat.cast_one] using
    smul_minimalCongruentLie F T hT IntegralModel.congruenceModelLieLattice r 1

end Langlands.Geometry.Building

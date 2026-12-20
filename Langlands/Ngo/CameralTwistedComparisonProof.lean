import Langlands.Ngo.CameralComparisonGluing
import Langlands.Ngo.CameralStabilizerChart
import Langlands.Ngo.CameralComparisonProof
import Langlands.Ngo.CameralFactorizationProof

/-! # The twisted cameral comparison for the Kostant centralizer -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.GroupScheme.Lie
universe u v w z

namespace Langlands.Ngo

/-- Descent of the split comparison and its characterization by the root conditions. -/
theorem cameralTwistedComparison_of_split (hcomp : CameralComparisonStatement.{u})
    (hfac : CameralFactorizationStatement.{u}) : CameralTwistedComparisonStatement.{u,v,w,z} := by
  intro k _ G _ p hc X _ I _ Y _ P e S f D _ ρ a A β hβ B V W U χ ε K F R
  have hb : RepresentsAdjoint G (adjointAction G) := (vectorActions G).adjoint_spec
  obtain ⟨j, hj, hu, _⟩ := hcomp k G p hc _ hb χ K.isCharacteristic ε K.isKostant
  have hj' := hfac k G p hc _ hb χ K.isCharacteristic ε K.isKostant j hj
  refine K.comparison_of_local j (F.evaluation.precomp R.incl) hj hu hc hβ R.root ?_
  intro T _ s c
  exact K.exists_local_comparison j (F.evaluation.precomp R.incl) s R.root hj'
    (K.stabilizerEquiv s c) (K.stabilizerEquiv_spec s c)

/-- The twisted Kostant stabilizer is uniquely identified with the cameral root subgroup. -/
theorem cameralTwistedComparison : CameralTwistedComparisonStatement.{u,v,w,z} :=
  cameralTwistedComparison_of_split.{u,v,w,z} cameralComparison.{u} cameralFactorization.{u}

end Langlands.Ngo

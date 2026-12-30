import Langlands.GroupScheme.KottwitzRankSignLocalReductionStatement
import Langlands.GroupScheme.KottwitzHasseInvariance
import Langlands.Global.CompletionPadic

/-! # From a pair of local Killing diagonals to all finite-place comparisons -/

open AlgebraicGeometry
universe u
namespace Langlands.GroupScheme
open KottwitzHilbert

set_option maxHeartbeats 1000000 in
theorem kottwitzRankSignLocalReduction : KottwitzRankSignLocalReductionStatement.{u} := by
  intro H F _ _ v G _ hG q _ m n a b ha hb
  let : ValuativeRel (v.adicCompletion F) := (Global.CompletionPadic.topologicalData v).valuativeRel
  have : IsNonarchimedeanLocalField (v.adicCompletion F) :=
    (Global.CompletionPadic.topologicalData v).localField
  have : CharZero (v.adicCompletion F) :=
    charZero_of_injective_algebraMap (algebraMap F (v.adicCompletion F)).injective
  obtain ⟨r, s, c, d, hc, hd, ⟨u, hu⟩, he⟩ := H G hG q
  rw [relative_finite, relative_eq_of_diagonals ha hb hc hd u hu]
  exact he

end Langlands.GroupScheme

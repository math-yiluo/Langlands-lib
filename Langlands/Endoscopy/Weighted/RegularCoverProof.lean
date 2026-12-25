import Langlands.Endoscopy.Weighted.RegularCover
import Langlands.Endoscopy.Weighted.RegularDescentProof
import Langlands.Endoscopy.Weighted.ToralOrbitClosedProof

/-! # Strongly regular comparison from covers and the two Lie inputs: proof -/

namespace Langlands.Endoscopy.Weighted.Unramified
open Nonstandard CentralProjection RationalLie ValuativeRel

universe v w e k a b d s t u z r f

/-- The image of a natural number in the residue field of a valued field
vanishes exactly when its valuation is not `1`. -/
private theorem residue_natCast_eq_zero_iff (K : Type) [Field K] [ValuativeRel K] (n : ℕ) :
    (n : IsLocalRing.ResidueField (valuation K).integer) = 0 ↔
      ¬ valuation K (n : K) = 1 := by
  rw [← map_natCast (IsLocalRing.residue (valuation K).integer), IsLocalRing.residue_eq_zero_iff,
    IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    (Valuation.integer.integers (valuation K)).isUnit_iff_valuation_eq_one, map_natCast]

/-- The residue field of the extension valuation has the characteristic of
the residue field of the base field: both valuations are integers for the
common integer model `U.R`. -/
private theorem model_charP {E : Type} [Field E] [ValuativeRel E] (U : ModelField E) :
    CharP (IsLocalRing.ResidueField (valuation E).integer)
      (ringChar (LocalField.ResidueField U.F)) := by
  refine ⟨fun n => ?_⟩
  rw [← CharP.cast_eq_zero_iff (LocalField.ResidueField U.F),
    residue_natCast_eq_zero_iff E n, residue_natCast_eq_zero_iff U.F n]
  have h := (U.comap.isUnit_iff_valuation_eq_one (x := (n : U.R))).symm.trans
    (U.integers.isUnit_iff_valuation_eq_one (x := (n : U.R)))
  rw [Valuation.comap_apply, map_natCast (algebraMap U.R U.F), map_natCast U.f.toRingHom] at h
  exact not_congr h

/-- The strongly regular identity, together with a comparison family on
distributions and its two evaluation identities, from geometric
presentations and the two local Lie equations. -/
theorem regularCover : RegularCoverStatement.{v,w,e,k,a,b,d,s,t,u,z,r,f} := by
  intro hr ht H E _ _ U _ N h2 hg ι P G hs hn
  let _ := model_charP U
  exact regularDescent.{0,u,e,z,0,0,e,e,k,a,b,d,e,0,f} U _ hg.1 ι P fun i j =>
    (G i j).cases_of_models toralOrbitClosed hr ht h2 hg H (hs i j) (hn i j)

end Langlands.Endoscopy.Weighted.Unramified

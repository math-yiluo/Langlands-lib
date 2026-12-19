import Langlands.Endoscopy.Weighted.CentralProjection.ProjectedUnit
import Langlands.Endoscopy.Weighted.CentralProjection.HyperspecialTestProof
import Langlands.Endoscopy.Weighted.CentralProjection.DescentValuationProof

/-! # Application to the two families of central projections -/

noncomputable section

open CategoryTheory AlgebraicGeometry ValuativeRel
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.CentralProjection

open GroupScheme Nonstandard Module

universe i u v w

/-- The unit calculation for any family of positive projections with bounded rank. -/
theorem retainsUnit_of_projections {E : Type u} [Field E] [ValuativeRel E] {p : ℕ}
    [CharP (IsLocalRing.ResidueField (valuation E).integer) p] (hp : p.Prime)
    {X : Type v} [AddCommGroup X] {x : X →+ E} (hrank : finrank ℤ X + 1 < p)
    (hx : PositiveProjections.{i} x) : RetainsUnit.{i} x := by
  intro R F S _ _ _ _ _ _ _ f hr hs G C _ _ j D e c b hj z a d he hz
  have hD : finrank ℤ D.Y + 1 < p := by rwa [datum_rank, e.toIntLinearEquiv.finrank_eq]
  obtain ⟨ha, hd⟩ := hx D e a d he
  obtain ⟨hcomap, hunit⟩ := (hyperspecialTest f hr hs G).2 C j p hp D hD c b hj
  obtain ⟨hz', ht⟩ := hunit z a hz ha
  exact ⟨ha, hd, hz', hcomap, ht⟩

theorem projectedUnit : ProjectedUnitStatement.{i,u,v,w} := by
  intro E _ T x
  constructor
  · intro U j χ
    exact congrArg (fun t : (DualNumber E)ˣ => t.val.snd) (Lie.characterValue_comp j χ x.val).symm
  intro _ p _ hp hx Y Γ _ _ _ _ _ ρ hi hr M G H eT eM eG eH g z d m he hs
  have hm : Positive m := fun χ => hx (eT χ)
  obtain ⟨hm', _, _, _, _, hh', _⟩ :=
    ((descentValuation (E := E) p hp).2 ρ hi hr).2.2 M G H eM eG eH m g z d he hs hm
  obtain ⟨rm, _, rh⟩ := descent_rank_bounds ρ hr M G H eM eG eH
  exact ⟨retainsUnit_of_projections hp rm hm', retainsUnit_of_projections hp rh hh'⟩

end Langlands.Endoscopy.Weighted.CentralProjection

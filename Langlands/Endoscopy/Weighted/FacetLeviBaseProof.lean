import Langlands.Endoscopy.Weighted.FacetLeviSpecialProof
import Langlands.Endoscopy.Weighted.FacetLeviInclusion
import Langlands.Endoscopy.Weighted.FacetSubsystemBoundsProof
import Langlands.Endoscopy.Weighted.FacetRestrictedHeightProof
import Langlands.GroupScheme.IntegralModel.SchematicClosureProof

/-! # A base for a rational Levi from the schematic closure -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped ValuativeRel CategoryTheory.MonObj

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 15000
set_option synthInstance.maxHeartbeats 120000

variable {D : BasedDatum.{i,x,y}} {R T : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}

/-- The schematic closure of a closed subgroup in the model of a base gives a
base of the subgroup once the subgroup is special at the same position and its
fixer is the preimage of the ambient fixer. -/
theorem Chart.Base.exists_restrict {v₀ : ToralPoint D ℚ} {C : Chart R P} {L : Chart T P}
    {s : T ⊆ R} {l : L.G ⟶ C.G} (G₀ : C.Base v₀) (hs : C.Restricts L s l)
    (hL : L.Special v₀)
    (hfix : ∀ g, L.Fixes v₀ g ↔ C.Fixes v₀ (rationalPoints.map l g)) :
    ∃ L₀ : L.Base v₀,
      L₀.model.integralPoints = G₀.model.integralPoints.comap (rationalPoints.map l) := by
  obtain ⟨M, φ, hφ⟩ := integralModelSchematicClosure _ _ _ G₀.model _ l hs.closed
  refine ⟨⟨M, hL, fun g => ?_⟩, hφ.integralPoints_eq_comap⟩
  rw [hφ.integralPoints_eq_comap, Subgroup.mem_comap, G₀.points, hfix]

/-- Speciality of the Levi and the inclusion of its full fixers into the ambient
full fixers give a special base of the Levi whose integral points are the
preimage of the ambient integral points. -/
theorem leviBase_of_special_of_inclusion (hsp : LeviSpecialStatement.{i,x,y,r,u})
    (hinc : LeviInclusionStatement.{i,x,y,r,u}) : LeviBaseStatement.{i,x,y,r,u} := by
  intro D I R T k _ _ F _ _ _ _ A B P W t v₀ N hp hr hv C L s l hc hw hs hq G₀
  exact G₀.exists_restrict hs (hsp hp hr hv hc hw hs hq ⟨G₀⟩)
    fun g => ⟨hinc hp hr hv hc hw hs hq g, hs.fixes_of_map⟩

/-- The subsystem motion theorem supplies the fixer comparison at the base
position, so it suffices to transfer speciality to the Levi. -/
theorem leviBase_of_special (hsp : LeviSpecialStatement.{i,x,y,r,u}) :
    LeviBaseStatement.{i,x,y,r,u} :=
  leviBase_of_special_of_inclusion hsp (leviInclusion_of_facetExtension
    (facetExtension_of_pieces subsystemBounds restrictedHeightStatement))

/-- A rational Levi chart inherits a special base whose integral points
are the preimage of the ambient base's integral points. -/
theorem leviBaseStatement : LeviBaseStatement.{i,x,y,r,u} :=
  leviBase_of_special leviSpecialStatement

end Langlands.Endoscopy.Weighted.Facet

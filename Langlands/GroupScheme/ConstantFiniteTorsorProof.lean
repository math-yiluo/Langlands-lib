import Langlands.GroupScheme.ConstantFiniteTorsor

/-! # Constant finite group torsors from the coproduct of graphs -/

universe u v

namespace Langlands.GroupScheme

open ConstantFinite

/-- The coproduct of the action graphs provides the shear isomorphism on the given scheme. -/
theorem constantFiniteTorsor : ConstantFiniteTorsorStatement.{u,v} := by
  intro S G _ _
  refine ⟨group_finite S G, group_etale S G, fun g => sectionHom_hom g,
    ⟨sectionsColimit S G⟩, fun Y => ⟨point_one Y, point_mul Y, point_inv Y⟩,
    fun _ b => point_groupIso b, ?_⟩
  intro X f A
  refine ⟨A.component_smul, fun _ b => A.pullbackAction_smul b, ?_⟩
  intro _ _ _ h
  exact ⟨A.torsor h, rfl, rfl⟩

end Langlands.GroupScheme

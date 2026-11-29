import Langlands.GroupScheme.Descent.FpqcSchemeSolutionGroup
import Langlands.AlgebraicGeometry.Morphisms.FpqcFiniteDescent
import Langlands.AlgebraicGeometry.AlgebraicSpace.ActionQuotientFinitenessProof

/-! # Geometric properties of a scheme solution along an fpqc cover -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.AlgebraicGeometry.AlgebraicSpace.ActionQuotientFiniteness
  (quasiCompact_descendsAlong_surjective_inf_quasiCompact)

universe u

namespace Langlands.GroupScheme.Descent.SchemeSolution

variable {B S : Scheme.{u}} {p : S ⟶ B} {G : GroupScheme S} {D : Datum p G}
  (s : SchemeSolution D) [Flat p] [Surjective p] [QuasiCompact p]

/-- Smoothness, separatedness and the two finite type conditions descend to the
structure map of the given quotient. -/
theorem fpqcGeometry (hsm : Smooth G.X.hom) (hsep : IsSeparated G.X.hom)
    (hlft : LocallyOfFiniteType G.X.hom) (hqc : QuasiCompact G.X.hom) :
    Smooth s.obj.hom ∧ IsSeparated s.obj.hom ∧ LocallyOfFiniteType s.obj.hom ∧
      QuasiCompact s.obj.hom := by
  let Q : MorphismProperty Scheme.{u} := @Surjective ⊓ @Flat ⊓ @QuasiCompact
  have hp : Q p := ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
  refine ⟨MorphismProperty.of_isPullback_of_descendsAlong (P := @Smooth) s.square hp hsm,
    MorphismProperty.of_isPullback_of_descendsAlong (P := @IsSeparated) s.square hp hsep,
    MorphismProperty.of_isPullback_of_descendsAlong (P := @LocallyOfFiniteType) s.square hp hlft,
    ?_⟩
  let := quasiCompact_descendsAlong_surjective_inf_quasiCompact
  exact MorphismProperty.of_isPullback_of_descendsAlong (P := @QuasiCompact)
    (Q := @Surjective ⊓ @QuasiCompact) s.square ⟨inferInstance, inferInstance⟩ hqc

include s in
/-- A solution on the underlying schemes gives a group solution with the reflected properties. -/
theorem exists_fpqcSolution (hsm : Smooth G.X.hom) (hsep : IsSeparated G.X.hom)
    (hlft : LocallyOfFiniteType G.X.hom) (hqc : QuasiCompact G.X.hom) :
    ∃ t : Solution D, Smooth t.obj.X.hom ∧ IsSeparated t.obj.X.hom ∧
      LocallyOfFiniteType t.obj.X.hom ∧ QuasiCompact t.obj.X.hom :=
  ⟨s.fpqcSolution, s.fpqcGeometry hsm hsep hlft hqc⟩

end Langlands.GroupScheme.Descent.SchemeSolution

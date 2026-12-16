import Langlands.GroupScheme.SchematicGroupIdentities
import Langlands.AbelianScheme.RelativeHomNeronExtension

/-! # Schematic dominance detects group identities -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme

variable {S T : Scheme.{u}} (b : T ⟶ S)
  [IsSchemeTheoreticallyDominant b] [QuasiCompact b]

/-- A quasi-compact schematically dominant base change detects equality of
scheme morphisms with flat source and separated target over the base. -/
theorem SchematicHomEquality.pullback_injective {X Y : Over S}
    [Flat X.hom] [IsSeparated Y.hom] {f g : X ⟶ Y}
    (h : (Over.pullback b).map f = (Over.pullback b).map g) : f = g := by
  apply SchematicHomEquality.over_hom_ext f g (pullback.fst X.hom b)
  have e := congrArg (fun a => a.left ≫ pullback.fst Y.hom b) h
  simpa only [Over.pullback_map_left, pullback.lift_fst] using e

variable (H : GroupScheme S) [Flat H.X.hom]

open CategoryTheory.Functor CategoryTheory.Functor.LaxMonoidal in
/-- Commutativity can be tested on a schematically dense family. -/
theorem isCommMonObj_of_schematicBaseChange [IsSeparated H.X.hom]
    (h : IsCommMonObj ((baseChange b).obj H).X) : IsCommMonObj H.X := by
  let F := Over.pullback b
  have : IsCommMonObj (F.obj H.X) := h
  have : Flat (H.X ⊗ H.X).hom := by
    rw [Over.tensorObj_hom]
    infer_instance
  refine ⟨SchematicHomEquality.pullback_injective b ?_⟩
  apply (cancel_epi (LaxMonoidal.μ F H.X H.X)).mp
  rw [Functor.map_comp, Functor.LaxBraided.braided_assoc, ← obj.μ_def,
    IsCommMonObj.mul_comm]

/-- The source of the multiplication identity is flat independently of the target. -/
theorem isMonHom_of_schematicBaseChange (G : GroupScheme S) [IsSeparated G.X.hom]
    (f : H.X ⟶ G.X) (h : IsMonHom ((Over.pullback b).map f)) : IsMonHom f := by
  have hu : AlgebraicGeometry.Flat (𝟙 S) := by infer_instance
  have : Flat (𝟙_ (Over S)).hom := by
    rw [Over.tensorUnit_hom]
    exact hu
  have : Flat (H.X ⊗ H.X).hom := by
    rw [Over.tensorObj_hom]
    infer_instance
  exact Langlands.AbelianScheme.isMonHom_of_map (Over.pullback b) f
    (fun _ _ => SchematicHomEquality.pullback_injective b)
    (fun _ _ => SchematicHomEquality.pullback_injective b)

theorem schematicGroupIdentities : SchematicGroupIdentitiesStatement.{u} := by
  intro S T b _ _ H _
  constructor
  · intro _ h
    exact isCommMonObj_of_schematicBaseChange b H h
  · intro G _ f h
    exact isMonHom_of_schematicBaseChange b H G f h

end Langlands.GroupScheme

import Langlands.GroupScheme.IntegralModel
import Langlands.AbelianScheme.RelativeHomNeronExtension

/-! # Commutativity of integral models of commutative groups

Base change to the generic fibre is injective on morphisms from a flat scheme to a
separated scheme over a domain (`Langlands.AbelianScheme.genericFibre_map_injective`). The
model group of an `IntegralModel` is flat and affine, so its group law is determined by its
generic fibre: an integral model of a commutative group is commutative.
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.IntegralModel

variable {R K : Type u} [CommRing R] [IsDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K]
  {G : GroupScheme (Spec (CommRingCat.of K))}

/-- Commutativity transports along isomorphisms of group schemes. -/
private theorem isCommMonObj_of_iso {S : Scheme.{u}} {G H : GroupScheme S} (e : G ≅ H)
    [IsCommMonObj H.X] : IsCommMonObj G.X := by
  apply (isCommMonObj_iff_isMulCommutative _).2
  intro U
  refine ⟨⟨fun x y => ?_⟩⟩
  apply (isoPointsEquiv e U).injective
  rw [map_mul, map_mul, mul_comm]

open CategoryTheory.Functor CategoryTheory.Functor.LaxMonoidal in
/-- An integral model of a commutative group scheme is a commutative group scheme: the two
multiplications `μ` and `β ≫ μ` of the flat affine model group agree after base change to the
generic fibre, hence agree. -/
theorem isCommMonObj_group (M : IntegralModel R K G) [IsCommMonObj G.X] :
    IsCommMonObj M.group.X := by
  have : IsCommMonObj M.genericFibre.X := isCommMonObj_of_iso M.genericIso
  let P := Over.pullback (Spec.algebraMap R K)
  have : IsCommMonObj (P.obj M.group.X) := this
  have hflat₂ : Flat (M.group.X ⊗ M.group.X).hom := by
    rw [Over.tensorObj_hom]
    infer_instance
  refine ⟨Langlands.AbelianScheme.genericFibre_map_injective K ?_⟩
  apply (cancel_epi (LaxMonoidal.μ P M.group.X M.group.X)).mp
  rw [Functor.map_comp, Functor.LaxBraided.braided_assoc, ← obj.μ_def,
    IsCommMonObj.mul_comm]

end Langlands.GroupScheme.IntegralModel

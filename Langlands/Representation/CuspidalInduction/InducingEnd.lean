import Langlands.Representation.CuspidalInduction.FullType

/-! Extend endomorphisms of the inducing space using its actual inclusion
map and the open induction adjunction. The extension acts by the conjugate
endomorphism on each translate, as in §12.3. -/
noncomputable section
namespace CuspidalInduction.InducingEnd
universe uk
variable {κ : Type uk} [Field κ]
open Langlands Langlands.Induction
universe u v
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {V : Type v} [AddCommGroup V] [Module κ V] {π : Representation κ G V}
    {H : Subgroup G} {ho : IsOpen (H : Set G)}
    {W : Subrepresentation (π.comp H.subtype)}
    (bij : Function.Bijective (inducedInclusion π H ho W))

local notation "EndW" => W.toRepresentation.IntertwiningMap W.toRepresentation
local notation "EndV" => π.IntertwiningMap π

def extend (T : EndW) : EndV :=
  let e := (inducedInclusion π H ho W).ofBijective bij
  (cosetSum H ho π W.toRepresentation ((inclusion π H W).comp T)).comp e.symm.toIntertwiningMap

theorem extend_apply (sm : IsSmooth W.toRepresentation) (T : EndW) (v : W.toSubmodule) :
    extend bij T v.val = (T v).val := by
  let e := (inducedInclusion π H ho W).ofBijective bij
  let y := unitMap H ho W.toRepresentation sm v
  have he : e y = v.val := cosetSum_comp_unitMap H ho π W.toRepresentation sm (inclusion π H W) v
  change cosetSum H ho π W.toRepresentation ((inclusion π H W).comp T) (e.symm v.val) = _
  rw [← he,e.symm_apply_apply]
  exact cosetSum_comp_unitMap H ho π W.toRepresentation sm ((inclusion π H W).comp T) v

theorem translate (sm : IsSmooth W.toRepresentation) (T : EndW) (g : G)
    (v : W.toSubmodule) : extend bij T (π g v.val) = π g (T v).val := by
  rw [(extend bij T).isIntertwining _ _ g,extend_apply bij sm]

variable (ir : π.IsIrreducible) (nz : W.toSubmodule ≠ ⊥)
omit [TopologicalSpace G] [IsTopologicalGroup G] in
include ir nz in
theorem ext_on_subspace {f g : EndV} (agree : ∀ w : W.toSubmodule, f w.val = g w.val) :
    f = g := by
  obtain ⟨v,hv,nv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nz
  apply sub_eq_zero.mp
  apply (Representation.IsIrreducible.injective_or_eq_zero (f - g)).resolve_left
  intro inj
  apply nv
  apply inj
  rw [map_zero]
  exact sub_eq_zero.mpr (agree ⟨v,hv⟩)

def extendHom (sm : IsSmooth W.toRepresentation) : EndW →ₐ[κ] EndV where
  toFun := extend bij
  map_one' := ext_on_subspace ir nz fun v => extend_apply bij sm 1 v
  map_zero' := ext_on_subspace ir nz fun v => extend_apply bij sm 0 v
  map_add' T S := ext_on_subspace ir nz fun v => by
    change extend bij (T + S) v.val = extend bij T v.val + extend bij S v.val
    rw [extend_apply bij sm,extend_apply bij sm,extend_apply bij sm]
    rfl
  map_mul' T S := ext_on_subspace ir nz fun v => by
    change extend bij (T * S) v.val = extend bij T (extend bij S v.val)
    rw [extend_apply bij sm,extend_apply bij sm,extend_apply bij sm]
    rfl
  commutes' c := ext_on_subspace ir nz fun v => extend_apply bij sm _ v

end CuspidalInduction.InducingEnd

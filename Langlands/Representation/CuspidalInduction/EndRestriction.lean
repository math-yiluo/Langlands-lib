import Langlands.Representation.CuspidalInduction.InducingEnd

/-! The inverse map is restriction on the same vector subspace, once it
is stable under the ambient endomorphisms. -/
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

variable (ir : π.IsIrreducible) (nz : W.toSubmodule ≠ ⊥)
    (sm : IsSmooth W.toRepresentation)
    (keeps : ∀ S : π.IntertwiningMap π, ∀ w : W.toSubmodule, S w.val ∈ W.toSubmodule)

def restrict (S : EndV) : EndW where
  toLinearMap := (S.toLinearMap.comp W.toSubmodule.subtype).codRestrict W.toSubmodule (keeps S)
  isIntertwining' g := LinearMap.ext fun w => Subtype.ext (S.isIntertwining _ _ g.val w.val)

def comparison : EndW ≃ₐ[κ] EndV :=
  AlgEquiv.ofBijective (extendHom bij ir nz sm) (by
    constructor
    · intro T R e
      ext v
      exact (extend_apply bij sm T v).symm.trans
        ((congrArg (fun a : EndV => a v.val) e).trans (extend_apply bij sm R v))
    · intro S
      exact ⟨restrict keeps S,ext_on_subspace ir nz (fun v => extend_apply bij sm (restrict keeps S) v)⟩)

theorem comparison_translate (T : EndW) (g : G) (v : W.toSubmodule) :
    comparison bij ir nz sm keeps T (π g v.val) = π g (T v).val :=
  translate bij sm T g v

theorem comparison_symm (S : EndV) (v : W.toSubmodule) :
    ((comparison bij ir nz sm keeps).symm S v).val = S v.val := by
  let e := comparison bij ir nz sm keeps
  exact (extend_apply bij sm (e.symm S) v).symm.trans
    (congrArg (fun a : EndV => a v.val) (e.apply_symm_apply S))

end CuspidalInduction.InducingEnd

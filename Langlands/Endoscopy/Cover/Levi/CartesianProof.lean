import Langlands.Endoscopy.Cover.Levi.Cartesian
import Mathlib.Topology.LocalAtTarget

/-! # A lift fixing the kernel identifies the source with the pullback -/

namespace Langlands.Endoscopy.Cover

open Langlands.GroupTheory

universe u v w r s

/-- The comparison associated to a lift of topological extensions is a continuous
multiplicative equivalence uniquely determined by its two coordinates. -/
theorem cartesianLift : CartesianLiftStatement.{u, v, w, r, s} := by
  intro A E B E' B' _ _ _ _ _ _ _ _ _ _ _ _ i p i' p' h h' f g hi hp
  have gi (a : A) : g (i a) = i' a := DFunLike.congr_fun hi a
  have pg (x : E) : p' (g x) = f (p x) := DFunLike.congr_fun hp x
  let L := pullbackLift p' f.toMonoidHom g.toMonoidHom p hp
  have hL : Continuous L :=
    (g.continuous.prodMk h.isOpenQuotientMap.continuous).subtype_mk _
  have hinj : Function.Injective L := by
    apply (injective_iff_map_eq_one L).mpr
    intro x hx
    have hx₁ : g x = 1 := congrArg (fun z => z.val.1) hx
    have hx₂ : p x = 1 := congrArg (fun z => z.val.2) hx
    obtain ⟨a, rfl⟩ := (h.mulExact x).mp hx₂
    have ha : a = 1 := h'.isClosedEmbedding.injective
      ((gi a).symm.trans (hx₁.trans (map_one i').symm))
    rw [ha, map_one]
  -- Retain a lift x of the second coordinate, so that the correction is continuous.
  let P : Set (E' × B) := pullbackSubgroup p' f.toMonoidHom
  let q : E' × E → E' × B := Prod.map id p
  let T := q ⁻¹' P
  let π : T → Pullback p' f.toMonoidHom := P.restrictPreimage q
  have hπ : IsOpenQuotientMap π :=
    (IsOpenQuotientMap.id.prodMap h.isOpenQuotientMap).restrictPreimage P
  have hex (z : T) : ∃ a, i' a = z.val.1 / g z.val.2 := by
    apply (h'.mulExact _).mp
    have hz : p' z.val.1 = f (p z.val.2) := z.property
    rw [map_div, pg, hz, div_self']
  obtain ⟨a, ha⟩ := Classical.axiomOfChoice hex
  have hca : Continuous a := by
    apply h'.isClosedEmbedding.isEmbedding.continuous_iff.mpr
    rw [show i' ∘ a = fun z => z.val.1 / g z.val.2 from funext ha]
    exact continuous_subtype_val.fst.div' (g.continuous.comp continuous_subtype_val.snd)
  let t : T → E := fun z => i (a z) * z.val.2
  have ht : Continuous t :=
    (h.isClosedEmbedding.continuous.comp hca).mul continuous_subtype_val.snd
  have hLt (z : T) : L (t z) = π z := by
    apply Subtype.ext
    change (g (i (a z) * z.val.2), p (i (a z) * z.val.2)) = (z.val.1, p z.val.2)
    rw [map_mul, gi, ha, div_mul_cancel, map_mul, h.mulExact.apply_apply_eq_one, one_mul]
  have hsurj : Function.Surjective L := by
    intro y
    obtain ⟨z, rfl⟩ := hπ.surjective y
    exact ⟨t z, hLt z⟩
  let e := MulEquiv.ofBijective L ⟨hinj, hsurj⟩
  have hinv : Continuous e.symm := by
    apply hπ.isQuotientMap.continuous_iff.mpr
    have he : e.symm ∘ π = t := funext fun z => e.symm_apply_eq.mpr (hLt z).symm
    exact he.symm ▸ ht
  refine ⟨{ e with continuous_toFun := hL, continuous_invFun := hinv },
    ⟨fun _ => ⟨rfl, rfl⟩, fun b => Prod.ext (gi b) (h.mulExact.apply_apply_eq_one b)⟩, ?_⟩
  intro d hd
  exact DFunLike.ext _ _ fun x => Subtype.ext (Prod.ext (hd.1 x).1 (hd.1 x).2)

end Langlands.Endoscopy.Cover

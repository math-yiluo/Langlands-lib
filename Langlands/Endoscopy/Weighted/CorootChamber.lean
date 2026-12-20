import Langlands.Endoscopy.Weighted.InducedDiagramProof
import Langlands.Endoscopy.Weighted.CorootImages

/-! # Adapted permutation bases from chambers on reflection subsystems -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard InducedDiagramProof Submodule IsAddIndecomposable

variable {D : BasedDatum} {Γ : Type*} [Group Γ] {ρ : Γ →* D.datum.Aut} {S R : Set D.I}

/-- A stable positive system on a reflection subsystem, with a distinguished face. -/
structure CorootChamber (ρ : Γ →* D.datum.Aut) (S R : Set D.I) where
  closed : IsClosedStable ρ R
  subset : S ⊆ R
  f : D.Y →ₗ[ℤ] ℤ
  regular : ∀ i ∈ R, f (D.datum.coroot i) ≠ 0
  positive : ∀ g i, i ∈ R → (0 < f (D.datum.coroot ((ρ g).indexEquiv i)) ↔
    0 < f (D.datum.coroot i))
  p : D.Y →ₗ[ℤ] ℤ
  nonneg : ∀ i ∈ R, 0 < f (D.datum.coroot i) → 0 ≤ p (D.datum.coroot i)
  face : ∀ i ∈ R, i ∈ S ↔ p (D.datum.coroot i) = 0

namespace CorootChamber

private theorem stable_base {I Y : Type*} [AddCommGroup Y] (v : I → Y) (f : Y →+ ℤ)
    (a : Equiv.Perm I) (u : Y ≃ₗ[ℤ] Y) (ha : ∀ i, v (a i) = u (v i))
    (hp : ∀ i, 0 < f (v (a i)) ↔ 0 < f (v i)) (i : I) :
    i ∈ baseOf v f ↔ a i ∈ baseOf v f := by
  constructor
  · rintro ⟨hi, h⟩
    refine ⟨(hp i).mpr hi, ?_⟩
    intro j hj k hk he
    obtain ⟨j, rfl⟩ := a.surjective j
    obtain ⟨k, rfl⟩ := a.surjective k
    rw [ha, ha, ha, ← map_add] at he
    rw [ha, ha, map_eq_zero_iff _ u.injective, map_eq_zero_iff _ u.injective]
    exact h j ((hp j).mp hj) k ((hp k).mp hk) (u.injective he)
  · rintro ⟨hi, h⟩
    refine ⟨(hp i).mp hi, ?_⟩
    intro j hj k hk he
    have h' := h (a j) ((hp j).mpr hj) (a k) ((hp k).mpr hk)
      (by rw [ha, ha, ha, he, map_add])
    rwa [ha, ha, map_eq_zero_iff _ u.injective, map_eq_zero_iff _ u.injective] at h'

variable (C : CorootChamber ρ S R)

def simple : Set R := baseOf (fun i : R => D.datum.coroot i.val) C.f.toAddMonoidHom

private def perm : Γ →* Equiv.Perm R :=
  (RootPairing.Equiv.indexHom _).comp (subAction ρ R C.closed.reflect C.closed.stable)

private theorem act (g : Γ) (i : R) :
    D.datum.coroot (C.perm g i).val = (ρ g).coweightEquiv.symm (D.datum.coroot i.val) := by
  change D.datum.coroot ((ρ g).indexEquiv i.val) = _
  rw [eq_comm, LinearEquiv.symm_apply_eq, RootPairing.Equiv.coweightEquiv_apply,
    RootPairing.Hom.coroot_coweightMap_apply, Equiv.symm_apply_apply]

private theorem perm_simple (g : Γ) (i : R) : i ∈ C.simple ↔ C.perm g i ∈ C.simple :=
  stable_base (fun j : R => D.datum.coroot j.val) C.f.toAddMonoidHom (C.perm g)
    (ρ g).coweightEquiv.symm (C.act g) (fun j => C.positive g j.val j.property) i

/-- The induced action on the indecomposable positive coroots. -/
def action : Γ →* Equiv.Perm C.simple where
  toFun g := (C.perm g).subtypeEquiv (C.perm_simple g)
  map_one' := by
    ext i
    change ((C.perm 1 i.val) : R).val = i.val.val
    rw [map_one]; rfl
  map_mul' a b := by
    ext i
    change (C.perm (a * b) i.val).val = (C.perm a (C.perm b i.val)).val
    rw [map_mul]; rfl

def vec (i : C.simple) := D.datum.coroot i.val.val

theorem independent : LinearIndependent ℤ C.vec := by
  let P := subDatum R C.closed.reflect
  exact P.flip.linearIndepOn_root_baseOf' (S := ℤ) C.f (fun i => C.regular i i.property)

private theorem decomposition (i : R) :
    D.datum.coroot i.val ∈ AddSubmonoid.closure (Set.range C.vec) ∨
    -D.datum.coroot i.val ∈ AddSubmonoid.closure (Set.range C.vec) := by
  let P := subDatum R C.closed.reflect
  let := P.indexNeg
  have he : Set.range C.vec = P.coroot '' baseOf P.coroot C.f.toAddMonoidHom := by
    ext y
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨j.val, j.property, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j, hj⟩, rfl⟩
  rw [he]
  exact mem_or_neg_mem_closure_baseOf P.coroot C.f.toAddMonoidHom i (C.regular i i.property)
    (by simp)

/-- The side of the chamber cut out by a nonnegative form generates the full integral
coroot lattice of its zero set. -/
theorem span_face (T : Set D.I) (ht : T ⊆ R) (p : D.Y →ₗ[ℤ] ℤ)
    (hp : ∀ i : C.simple, 0 ≤ p (C.vec i)) (hz : ∀ i ∈ R, i ∈ T ↔ p (D.datum.coroot i) = 0) :
    span ℤ (C.vec '' {i | i.val.val ∈ T}) = span ℤ (D.datum.coroot '' T) := by
  let L := span ℤ (C.vec '' {i | i.val.val ∈ T})
  have aux (y : D.Y) (hy : y ∈ AddSubmonoid.closure (Set.range C.vec)) :
      0 ≤ p y ∧ (p y = 0 → y ∈ L) := by
    induction hy using AddSubmonoid.closure_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      exact ⟨hp i, fun h => subset_span ⟨i, (hz _ i.val.property).mpr h, rfl⟩⟩
    | zero => exact ⟨(map_zero p).ge, fun _ => L.zero_mem⟩
    | add x y _ _ hx hy =>
      rw [map_add]
      refine ⟨add_nonneg hx.1 hy.1, fun h => ?_⟩
      obtain ⟨hx0, hy0⟩ := (add_eq_zero_iff_of_nonneg hx.1 hy.1).mp h
      exact L.add_mem (hx.2 hx0) (hy.2 hy0)
  apply le_antisymm
  · apply span_mono
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨i.val.val, hi, rfl⟩
  · apply span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    have h := (hz i (ht hi)).mp hi
    rcases C.decomposition ⟨i, ht hi⟩ with hpos | hneg
    · exact (aux _ hpos).2 h
    · exact L.neg_mem_iff.mp ((aux _ hneg).2 (by rw [map_neg, h, neg_zero]))

theorem span_full : span ℤ (Set.range C.vec) = span ℤ (D.datum.coroot '' R) := by
  have he : {i : C.simple | i.val.val ∈ R} = Set.univ := Set.eq_univ_of_forall fun i => i.val.property
  have h := C.span_face R (Set.Subset.refl _) 0 (fun _ => le_rfl)
    (fun _ hi => iff_of_true hi rfl)
  rwa [he, Set.image_univ] at h

theorem span_base :
    span ℤ (C.vec '' {i | i.val.val ∈ S}) = span ℤ (D.datum.coroot '' S) :=
  C.span_face S C.subset C.p (fun i => C.nonneg _ i.val.property i.property.1) C.face

/-- Transport the basis along any enumeration in the small index universe. -/
def adapted {J : Type} (b : J ≃ C.simple) :
    AdaptedCoroots D ρ S R ((Equiv.permCongrHom b.symm).toMonoidHom.comp C.action)
      {i | (b i).val.val ∈ S} where
  vec := C.vec ∘ b
  independent := C.independent.comp b b.injective
  full := by rw [Set.range_comp, b.surjective.range_eq, Set.image_univ, C.span_full]
  base := by
    rw [Set.image_comp, ← C.span_base]
    have he : b '' {i | (b i).val.val ∈ S} = {i : C.simple | i.val.val ∈ S} :=
      Set.image_preimage_eq {i : C.simple | i.val.val ∈ S} b.surjective
    rw [he]
  equivariant g i := by
    change _ = C.vec (b (b.symm (C.action g (b i))))
    rw [b.apply_symm_apply]
    exact (C.act g (b i).val).symm

include C in
theorem exists_adapted : ∃ (J : Type) (τ : Γ →* Equiv.Perm J) (U : Set J),
    Nonempty (AdaptedCoroots D ρ S R τ U) := by
  let := Fintype.ofFinite C.simple
  exact ⟨_, _, _, ⟨C.adapted (Fintype.equivFin C.simple).symm⟩⟩

end CorootChamber
end Langlands.Endoscopy.Weighted

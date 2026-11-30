import Langlands.CategoryTheory.Galois.FiberKernels
import Mathlib.Algebra.Group.Shrink
import Mathlib.Basic.Countable.Small

/-!
# Objects of a Galois category with prescribed action kernel

For a Galois category `C` with fibre functor `F` and an open normal subgroup `W` of `Aut F`,
there is an object `X` of `C` whose fibre kernel `fiberKernel F X` is `W`
(`exists_fiberKernel_eq`): an automorphism of `F` acts trivially on `F X` exactly when it lies in
`W` (`exists_obj_smul_eq_self_iff_mem`). This is the case of
`Langlands.CategoryTheory.Galois.exists_fiberKernel_eq_comap` for the quotient map
`Aut F → Aut F ⧸ W`, the finite quotient being moved to the universe of the fibres. The module
also records elementary facts on trivial actions on fibres.
-/

universe w u₁ u₂

open CategoryTheory PreGaloisCategory

namespace Langlands.CategoryTheory.Galois

/-- An automorphism of a functor `F` to finite types acts trivially on the fibre of `X` exactly
when it acts trivially on the fibre of an isomorphic object `Y`. -/
theorem forall_smul_eq_self_iff_of_iso {C : Type u₁} [Category.{u₂} C] (F : C ⥤ FintypeCat.{w})
    {X Y : C} (i : X ≅ Y) (g : Aut F) :
    (∀ x : F.obj X, g • x = x) ↔ ∀ y : F.obj Y, g • y = y := by
  have key {X Y : C} (i : X ≅ Y) (h : ∀ x : F.obj X, g • x = x) (y : F.obj Y) : g • y = y := by
    have hy : F.map i.hom (F.map i.inv y) = y := by
      rw [← FintypeCat.comp_apply, ← F.map_comp, i.inv_hom_id, F.map_id, FintypeCat.id_apply]
    rw [← hy, mulAction_naturality, h]
  exact ⟨key i, key i.symm⟩

/-- An automorphism of a functor to finite types acting trivially on every fibre is the
identity. -/
theorem eq_one_of_forall_smul_eq_self {C : Type u₁} [Category.{u₂} C] {F : C ⥤ FintypeCat.{w}}
    {g : Aut F} (h : ∀ (X : C) (x : F.obj X), g • x = x) : g = 1 := by
  apply Aut.ext
  apply Iso.ext
  ext X x
  exact h X x

variable {C : Type u₁} [Category.{u₂} C] [GaloisCategory C] (F : C ⥤ FintypeCat.{w})
  [FiberFunctor F]

/-- **An object with fibre kernel `W`.** For an open normal subgroup `W` of `Aut F` there is an
object `X` whose fibre kernel is `W`. -/
theorem exists_fiberKernel_eq (W : Subgroup (Aut F)) [W.Normal]
    (hW : IsOpen (W : Set (Aut F))) : ∃ X : C, fiberKernel F X = W := by
  have : Finite (Aut F ⧸ W) := W.quotient_finite_of_isOpen hW
  have : Finite (Shrink.{w} (Aut F ⧸ W)) := Finite.of_equiv _ (equivShrink _)
  let ε : Shrink.{w} (Aut F ⧸ W) ≃* Aut F ⧸ W := Shrink.mulEquiv
  let q : Aut F →* Shrink.{w} (Aut F ⧸ W) := ε.symm.toMonoidHom.comp (QuotientGroup.mk' W)
  have hq : q.ker = W := by
    ext g
    rw [MonoidHom.mem_ker]
    change ε.symm (QuotientGroup.mk' W g) = 1 ↔ _
    rw [MulEquiv.map_eq_one_iff, ← MonoidHom.mem_ker, QuotientGroup.ker_mk']
  obtain ⟨X, hX⟩ := exists_fiberKernel_eq_comap F q (by rw [hq]; exact hW) ⊥
  exact ⟨X, hX.trans ((MonoidHom.comap_bot q).trans hq)⟩

/-- **An object with action kernel `W`.** For an open normal subgroup `W` of `Aut F` there is an
object `X` such that `g : Aut F` acts trivially on `F X` exactly when `g ∈ W`. -/
theorem exists_obj_smul_eq_self_iff_mem (W : Subgroup (Aut F)) [W.Normal]
    (hW : IsOpen (W : Set (Aut F))) :
    ∃ X : C, ∀ g : Aut F, (∀ x : F.obj X, g • x = x) ↔ g ∈ W := by
  obtain ⟨X, hX⟩ := exists_fiberKernel_eq F W hW
  exact ⟨X, fun g => (mem_fiberKernel_iff F).symm.trans (hX ▸ Iff.rfl)⟩

end Langlands.CategoryTheory.Galois

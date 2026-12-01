import Langlands.AlgebraicGeometry.AffineCechDeRhamCupCocycles

/-! # The cup of degree-one de Rham classes in degree two -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 680000

namespace Langlands.AlgebraicGeometry.AffineCechDeRham

variable {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
  (U : Scheme.AffineOpenCover.{u} X) [Smooth f] [IsSeparated f] [Finite U.I₀]

/-- Include the degree-two classes in the module of all cochains modulo total boundaries. -/
def h2ToDegreeTwoQuotient : H2 f U →ₗ[R] (C2 f U ⧸ (D1 f U).range) :=
  (boundariesTwo f U).liftQ ((D1 f U).range.mkQ.comp (cocyclesTwo f U).subtype) (by
    rintro _ ⟨x, rfl⟩
    change (D1 f U).range.mkQ (D1 f U x) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact LinearMap.mem_range_self _ _)

@[simp]
lemma h2ToDegreeTwoQuotient_class (x : cocyclesTwo f U) :
    h2ToDegreeTwoQuotient f U ((boundariesTwo f U).mkQ x) = (D1 f U).range.mkQ x.val := rfl

/-- A class in the kernel quotient is determined by its image among all cochains modulo boundaries. -/
lemma h2ToDegreeTwoQuotient_injective : Function.Injective (h2ToDegreeTwoQuotient f U) := by
  intro x y h
  obtain ⟨x, rfl⟩ := (boundariesTwo f U).mkQ_surjective x
  obtain ⟨y, rfl⟩ := (boundariesTwo f U).mkQ_surjective y
  rw [h2ToDegreeTwoQuotient_class, h2ToDegreeTwoQuotient_class, Submodule.mkQ_apply,
    Submodule.mkQ_apply, Submodule.Quotient.eq] at h
  exact (mk_eq_mk_iff f U x y).mpr h

private lemma cupH1ToDegreeTwoQuotient_mem_range (x y : H1 f U) :
    cupH1ToDegreeTwoQuotient f U x y ∈ (h2ToDegreeTwoQuotient f U).range := by
  obtain ⟨x, rfl⟩ := (boundaries f U).mkQ_surjective x
  obtain ⟨y, rfl⟩ := (boundaries f U).mkQ_surjective y
  exact ⟨(boundariesTwo f U).mkQ ⟨_, cupOneCochain_mem_cocyclesTwo f U x y⟩, rfl⟩

/-- Cup product of degree-one de Rham classes, with values in actual degree-two de Rham cohomology. -/
def cupH1ToH2 : H1 f U →ₗ[R] H1 f U →ₗ[R] H2 f U :=
  (cupH1ToDegreeTwoQuotient f U).codRestrict₂ (h2ToDegreeTwoQuotient f U)
    (h2ToDegreeTwoQuotient_injective f U) (cupH1ToDegreeTwoQuotient_mem_range f U)

@[simp]
lemma h2ToDegreeTwoQuotient_cupH1ToH2 (x y : H1 f U) :
    h2ToDegreeTwoQuotient f U (cupH1ToH2 f U x y) = cupH1ToDegreeTwoQuotient f U x y :=
  LinearMap.codRestrict₂_apply _ _ _ _ x y

/-- The actual cup class is represented by the cup cochain on the two chosen cocycles. -/
lemma cupH1ToH2_class (x y : cocycles f U) :
    cupH1ToH2 f U ((boundaries f U).mkQ x) ((boundaries f U).mkQ y) =
      (boundariesTwo f U).mkQ ⟨_, cupOneCochain_mem_cocyclesTwo f U x y⟩ :=
  (h2ToDegreeTwoQuotient_injective f U) (h2ToDegreeTwoQuotient_cupH1ToH2 f U _ _)

/-- Interchanging the two degree-one factors negates their cup class. -/
theorem cupH1ToH2_swap (x y : H1 f U) : cupH1ToH2 f U x y = -cupH1ToH2 f U y x := by
  obtain ⟨x, rfl⟩ := (boundaries f U).mkQ_surjective x
  obtain ⟨y, rfl⟩ := (boundaries f U).mkQ_surjective y
  apply eq_neg_of_add_eq_zero_left
  apply (h2ToDegreeTwoQuotient_injective f U)
  rw [map_add, map_zero, h2ToDegreeTwoQuotient_cupH1ToH2, h2ToDegreeTwoQuotient_cupH1ToH2,
    cupH1ToDegreeTwoQuotient_class, cupH1ToDegreeTwoQuotient_class, ← map_add,
    cupOneCochain_add_swap, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact LinearMap.mem_range_self _ _

end Langlands.AlgebraicGeometry.AffineCechDeRham

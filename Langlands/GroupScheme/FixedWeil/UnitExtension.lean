import Langlands.GroupScheme.FixedWeil
import Mathlib.RingTheory.Flat.Basic

/-! # Lifting equivariant points one unit at a time -/

noncomputable section
set_option autoImplicit false

universe u v

open CategoryTheory
open scoped TensorProduct

namespace Langlands.GroupScheme.FixedWeil

variable {R B X : Type u} [CommRing R] [CommRing B] [Algebra R B] [AddCommGroup X]
  {W : Type v} [Group W] {ρ : W →* (B →ₐ[R] B)} {τ : W →* (X ≃ₗ[ℤ] X)}
  {A C D : CommAlgCat.{u} (CommRingCat.of R)}

/-- Extension of the coefficient algebra in a unit over the cover. -/
def extendUnit (B : Type u) [CommRing B] [Algebra R B] (f : A ⟶ C) :
    (B ⊗[R] A)ˣ →* (B ⊗[R] C)ˣ :=
  Units.map ((AffineWeil.tensorFunctor R B).map f).hom.toMonoidHom

theorem extendUnit_comp (f : A ⟶ C) (g : C ⟶ D) (x : (B ⊗[R] A)ˣ) :
    extendUnit B (f ≫ g) x = extendUnit B g (extendUnit B f x) := by
  apply Units.ext
  exact ConcreteCategory.congr_hom ((AffineWeil.tensorFunctor R B).map_comp f g) x.val

theorem extendUnit_injective [Module.Flat R B] {f : A ⟶ C} (hf : Function.Injective f) :
    Function.Injective (extendUnit B f) := by
  intro x y h
  apply Units.ext
  apply Module.Flat.lTensor_preserves_injective_linearMap (M := B) f.hom.toLinearMap hf
  exact congrArg Units.val h

theorem extendUnit_act (f : A ⟶ C) (w : W) (x : (B ⊗[R] A)ˣ) :
    extendUnit B f (Units.map (act ρ A w).toMonoidHom x) =
      Units.map (act ρ C w).toMonoidHom (extendUnit B f x) := by
  apply Units.ext
  exact act_naturality ρ f w _

theorem map_val_apply (f : A ⟶ C) (x : points ρ τ A) (m : Multiplicative X) :
    (map ρ τ f x).val m = extendUnit B f (x.val m) := rfl

/-- If the map on units is injective, membership in the image of fixed Weil
points can be tested separately on all characters. -/
theorem mem_range_map_iff (f : A ⟶ C) (hi : Function.Injective (extendUnit B f))
    (x : points ρ τ C) :
    x ∈ (map ρ τ f).range ↔ ∀ m, x.val m ∈ (extendUnit B f).range := by
  constructor
  · rintro ⟨y, rfl⟩ m
    exact ⟨y.val m, rfl⟩
  · intro h
    choose y hy using (show ∀ m, ∃ u, extendUnit B f u = x.val m from h)
    let ψ : Multiplicative X →* (B ⊗[R] A)ˣ :=
      { toFun := y
        map_one' := hi (by rw [hy, map_one, map_one])
        map_mul' := fun m n => hi (by rw [hy, map_mul, map_mul, hy, hy]) }
    have hψ : ψ ∈ points ρ τ A := by
      intro w m
      apply hi
      change extendUnit B f (y _) = extendUnit B f (Units.map _ (y _))
      rw [hy, extendUnit_act, hy, x.property w m]
    exact ⟨⟨ψ, hψ⟩, Subtype.ext (MonoidHom.ext hy)⟩

/-- Every unit is the product of one from each of the two coefficient algebras. -/
def FactorsUnits (B : Type u) [CommRing B] [Algebra R B] (i : A ⟶ C) (j : D ⟶ C) : Prop :=
  ∀ x : (B ⊗[R] C)ˣ, ∃ y z, x = extendUnit B j y * extendUnit B i z

/-- A coefficient endomorphism fixing the second factor and preserving the first
changes an equivariant point only by a point from the first factor. -/
theorem FactorsUnits.ratio_mem_range {i : A ⟶ C} {j : D ⟶ C}
    (h : FactorsUnits B i j) (hi : Function.Injective (extendUnit B i))
    (σ : C ⟶ C) (s : A ⟶ A) (hs : i ≫ σ = s ≫ i) (hσ : j ≫ σ = j)
    (x : points ρ τ C) :
    x⁻¹ * map ρ τ σ x ∈ (map ρ τ i).range := by
  rw [mem_range_map_iff i hi]
  intro m
  change (x.val m)⁻¹ * extendUnit B σ (x.val m) ∈ (extendUnit B i).range
  obtain ⟨y, z, hz⟩ := h (x.val m)
  refine ⟨z⁻¹ * extendUnit B s z, ?_⟩
  rw [hz, map_mul, map_inv, map_mul, ← extendUnit_comp j σ, ← extendUnit_comp i σ,
    hσ, hs, extendUnit_comp, mul_inv_rev, mul_assoc, inv_mul_cancel_left]

end Langlands.GroupScheme.FixedWeil

import Langlands.Covering.KazhdanPatterson.CorootDefectConjugation
import Langlands.Covering.KazhdanPatterson.SteinbergPushout

/-! # From a chosen Steinberg root defect to every type A root -/

namespace Langlands.KazhdanPatterson

open Covering.BrylinskiDeligne
open GroupExtensionPushout (Section)
open Matrix (SpecialLinearGroup)
open NormalizedTwoCocycle.Extension (inl inl_injective projection projection_surjective)

attribute [local instance] trivialCoefficientAction

universe u v

section RootWord

variable {r : ℕ} {F : Type u} [Field F] {W : Type v} [Group W]
  {p : W →* SpecialLinearGroup (Fin (r + 1)) F}
  (n : ℕ) (hp : Function.Surjective p) (hn : (n : F) ≠ 0)
  (hc : p.ker ≤ Subgroup.center W) (hk : ∀ z ∈ p.ker, z ^ n = 1)
  (f : TypeASteinbergGroup r F →* W) (hf : p.comp f = typeASteinbergProjection r F)

include hn hc hk hf in
private theorem typeASteinberg_map_torusWord_eq_rootCoroot (α : TypeARoot (r + 1)) (x : Fˣ) :
    f (SteinbergGroup.torusWord (typeASteinbergData r) α x) =
      rootCorootPowerLift n hp α.property x := by
  change f (SteinbergGroup.weylWord (typeASteinbergData r) α x *
    SteinbergGroup.weylWord (typeASteinbergData r) α (-1)) = _
  rw [map_mul, typeASteinberg_map_weyl_eq_powerLift n hp hn hc hk f hf,
    typeASteinberg_map_weyl_eq_powerLift n hp hn hc hk f hf]
  rw [rootWeylPowerLift_neg n hp hn hc hk]
  rfl

include hf in
/-- Every torus defect is carried to the defect of the canonical coroot lift. -/
theorem typeASteinberg_map_defect_eq_rootCoroot (α : TypeARoot (r + 1)) (x y : Fˣ) :
    f (typeASteinbergDefect α x y).val = (rootCorootPowerDefect n hp hn hc hk α.property x y).val := by
  change f (SteinbergGroup.torusWord (typeASteinbergData r) α x *
    SteinbergGroup.torusWord (typeASteinbergData r) α y *
    (SteinbergGroup.torusWord (typeASteinbergData r) α (x * y))⁻¹) = _
  simp only [map_mul, map_inv, typeASteinberg_map_torusWord_eq_rootCoroot n hp hn hc hk f hf]
  rfl

end RootWord

section Pushout

variable {r : ℕ} {F A : Type u} [Field F] [CommGroup A]
  (hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
  (ρ : (typeASteinbergProjection r F).ker →* A)

/-- The canonical homomorphism into the cocycle coordinates of the type A pushout. -/
noncomputable def steinbergPushoutHom : TypeASteinbergGroup r F →*
    (steinbergPushoutCocycle (r := r) (F := F) (A := A) hc ρ).Extension :=
  (Section.ofSurjective (q := typeASteinbergProjection r F)
    (typeASteinbergProjection_surjective r F)).centralPushoutHom ρ hc

@[simp]
theorem steinbergPushoutHom_kernel (k : (typeASteinbergProjection r F).ker) :
    steinbergPushoutHom hc ρ k.val =
      inl (steinbergPushoutCocycle (r := r) (F := F) (A := A) hc ρ) (ρ k) :=
  (Section.ofSurjective (q := typeASteinbergProjection r F)
    (typeASteinbergProjection_surjective r F)).centralPushoutHom_kernel ρ hc k

variable (n : ℕ) (hn : (n : F) ≠ 0) (hA : ∀ a : A, a ^ n = 1) (B : Fˣ →* Fˣ →* A)

include hc hn hA in
/-- A bilinear coefficient formula on one chosen Steinberg root determines the coefficient
on every root in the finite-exponent pushout. -/
theorem steinbergDefectCoefficient_of_one (β : TypeARoot (r + 1))
    (hβ : ∀ x y, ρ (typeASteinbergDefect β x y) = B x y)
    (α : TypeARoot (r + 1)) (x y : Fˣ) :
    ρ (typeASteinbergDefect α x y) = B x y := by
  let σ := steinbergPushoutCocycle (r := r) (F := F) (A := A) hc ρ
  let hp := projection_surjective σ
  let hg := σ.ker_projection_le_center
  let hk := σ.ker_projection_pow n hA
  let f := steinbergPushoutHom hc ρ
  have hf : (projection σ).comp f = typeASteinbergProjection r F := rfl
  have hmap (γ : TypeARoot (r + 1)) (a b : Fˣ) :
      f (typeASteinbergDefect γ a b).val = (rootCorootPowerDefect n hp hn hg hk γ.property a b).val :=
    typeASteinberg_map_defect_eq_rootCoroot n hp hn hg hk f hf γ a b
  have hroot (a b : Fˣ) :
      (rootCorootPowerDefect n hp hn hg hk β.property a b).val = inl σ (B a b) := by
    calc
      _ = f (typeASteinbergDefect β a b).val := (hmap β a b).symm
      _ = inl σ (ρ (typeASteinbergDefect β a b)) := steinbergPushoutHom_kernel hc ρ _
      _ = _ := congrArg (inl σ) (hβ a b)
  apply inl_injective σ
  calc
    _ = f (typeASteinbergDefect α x y).val := (steinbergPushoutHom_kernel hc ρ _).symm
    _ = (rootCorootPowerDefect n hp hn hg hk α.property x y).val := hmap α x y
    _ = _ := rootCorootPowerDefect_eq_of_bilinear n hp hn hg hk
      (inl σ) σ.inl_mem_center B β.property hroot α.property x y

end Pushout

end Langlands.KazhdanPatterson

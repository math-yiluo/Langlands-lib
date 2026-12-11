import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Instances.AddCircle.Defs

/-! # Extension of unitary characters from subgroups of commutative groups -/

noncomputable section

namespace Langlands.Group.UnitaryCharacterExtension

universe u v

/-- The inverse of the circle parametrization is additive. -/
private theorem homeomorphCircle_symm_mul (a b : Circle) :
    (AddCircle.homeomorphCircle (one_ne_zero' ℝ)).symm (a * b) =
      (AddCircle.homeomorphCircle (one_ne_zero' ℝ)).symm a +
        (AddCircle.homeomorphCircle (one_ne_zero' ℝ)).symm b := by
  set e := AddCircle.homeomorphCircle (one_ne_zero' ℝ)
  apply e.injective
  rw [e.apply_symm_apply, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_add,
    ← AddCircle.homeomorphCircle_apply (one_ne_zero' ℝ),
    ← AddCircle.homeomorphCircle_apply (one_ne_zero' ℝ), e.apply_symm_apply, e.apply_symm_apply]

/-- A circle-valued character of a subgroup of a commutative group extends to the whole group.
The circle is divisible, hence an injective abelian group (Baer's criterion). -/
theorem exists_circle_extension {D : Type u} [CommGroup D] (H : Subgroup D) (φ : H →* Circle) :
    ∃ ψ : D →* Circle, ∀ h : H, ψ h = φ h := by
  set e := AddCircle.homeomorphCircle (one_ne_zero' ℝ)
  let g : Additive H →+ AddCircle (1 : ℝ) :=
    { toFun := fun h => e.symm (φ (Additive.toMul h))
      map_zero' := by
        apply e.injective
        rw [e.apply_symm_apply, AddCircle.homeomorphCircle_apply]
        simp
      map_add' := fun a b => by
        simp only [toMul_add, map_mul]
        exact homeomorphCircle_symm_mul _ _ }
  let f : Additive H →+ Additive D := MonoidHom.toAdditive H.subtype
  have hf : Function.Injective f := Subtype.val_injective
  obtain ⟨h, hh⟩ := (Module.Baer.of_divisible (AddCircle (1 : ℝ))).extension_property_addMonoidHom
    f hf g
  refine ⟨{ toFun := fun d => AddCircle.toCircle (h (Additive.ofMul d))
            map_one' := by simp
            map_mul' := fun a b => by simp [AddCircle.toCircle_add] }, fun x => ?_⟩
  have hx := congrArg (fun F : Additive H →+ AddCircle (1 : ℝ) => F (Additive.ofMul x)) hh
  simp only [AddMonoidHom.coe_comp, Function.comp_apply] at hx
  change AddCircle.toCircle (h (f (Additive.ofMul x))) = φ x
  rw [hx, ← AddCircle.homeomorphCircle_apply (one_ne_zero' ℝ)]
  exact e.apply_symm_apply _

/-- A complex character of norm one, viewed in the circle. -/
def toCircle {M : Type v} [Group M] (χ : M →* ℂˣ) (hχ : ∀ m, ‖(χ m : ℂ)‖ = 1) : M →* Circle where
  toFun m := ⟨(χ m : ℂ), mem_sphere_zero_iff_norm.2 (hχ m)⟩
  map_one' := Circle.ext (by simp)
  map_mul' a b := Circle.ext (by
    change ((χ (a * b) : ℂˣ) : ℂ) = ((χ a : ℂˣ) : ℂ) * ((χ b : ℂˣ) : ℂ)
    simp)

@[simp] theorem coe_toCircle {M : Type v} [Group M] (χ : M →* ℂˣ) (hχ : ∀ m, ‖(χ m : ℂ)‖ = 1)
    (m : M) : ((toCircle χ hχ m : Circle) : ℂ) = χ m := rfl

/-- **Extension with prescribed values.** Let `D` be commutative, `c : K →* D` and
`s : Z →* D` homomorphisms, and `θ : Z →* ℂˣ` a unitary character which is trivial at every
`z` with `s z ∈ range c`. Then there is a unitary character of `D` trivial on the range of `c`
whose pullback along `s` is `θ`. -/
theorem exists_unitary_extension {D : Type u} [CommGroup D] {K Z : Type v} [Group K] [Group Z]
    (c : K →* D) (s : Z →* D) (θ : Z →* ℂˣ) (hθ : ∀ z, ‖(θ z : ℂ)‖ = 1)
    (hker : ∀ z, s z ∈ c.range → θ z = 1) :
    ∃ ξ : D →* ℂˣ, (∀ d, ‖(ξ d : ℂ)‖ = 1) ∧ (∀ x, ξ (c x) = 1) ∧ ∀ z, ξ (s z) = θ z := by
  let π : K × Z →* D :=
    { toFun := fun p => c p.1 * s p.2
      map_one' := by simp
      map_mul' := fun p q => by
        simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
        exact mul_mul_mul_comm _ _ _ _ }
  let θ' : K × Z →* Circle := (toCircle θ hθ).comp (MonoidHom.snd K Z)
  have hle : π.ker ≤ θ'.ker := by
    rintro ⟨x, z⟩ hp
    change c x * s z = 1 at hp
    have hz : s z ∈ c.range := ⟨x⁻¹, by rw [map_inv]; exact (eq_inv_of_mul_eq_one_right hp).symm⟩
    change toCircle θ hθ z = 1
    exact Circle.ext (by simp [hker z hz])
  let φ : π.range →* Circle :=
    (QuotientGroup.lift π.ker θ' hle).comp (QuotientGroup.quotientKerEquivRange π).symm.toMonoidHom
  have hφ : ∀ p : K × Z, φ ⟨π p, p, rfl⟩ = θ' p := by
    intro p
    have : (QuotientGroup.quotientKerEquivRange π).symm ⟨π p, p, rfl⟩ =
        (QuotientGroup.mk p : (K × Z) ⧸ π.ker) := by
      apply (QuotientGroup.quotientKerEquivRange π).injective
      rw [MulEquiv.apply_symm_apply]
      rfl
    simp only [φ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, this]
    rfl
  obtain ⟨ψ, hψ⟩ := exists_circle_extension π.range φ
  refine ⟨Circle.toUnits.comp ψ, fun d => by simp, fun x => ?_, fun z => ?_⟩
  · have h := hψ ⟨π (x, 1), (x, 1), rfl⟩
    rw [hφ] at h
    have hx : π (x, 1) = c x := by simp [π]
    apply Units.ext
    simp only [MonoidHom.comp_apply, Circle.toUnits_apply, Units.val_mk0, Units.val_one]
    rw [← hx]
    change ((ψ (π (x, 1)) : Circle) : ℂ) = 1
    rw [h]
    simp [θ']
  · have h := hψ ⟨π (1, z), (1, z), rfl⟩
    rw [hφ] at h
    have hz : π (1, z) = s z := by simp [π]
    apply Units.ext
    simp only [MonoidHom.comp_apply, Circle.toUnits_apply, Units.val_mk0]
    rw [← hz]
    change ((ψ (π (1, z)) : Circle) : ℂ) = θ z
    rw [h]
    simp [θ']

end Langlands.Group.UnitaryCharacterExtension

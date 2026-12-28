import Langlands.Endoscopy.GeometricTransfer.KAngularCocycle
import Langlands.Endoscopy.GeometricTransfer.KPolarLift

/-! # Extending a torus normalizer representative over the real Weil group -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.RealPhase
open Langlands.Weil.Archimedean
local notation "ω" => RealWeil.j
local notation "ι" => RealWeil.ofComplex
variable {M G : Type} [CommGroup M] [Group G]

namespace Characters

/-- An invariant torus point is a norm times the sign of an anti-invariant
cocharacter. The logarithm need not be invariant. -/
theorem invariant_square [Module.Free ℤ (Additive M)] (C : Characters M) (d : M →* ℂˣ)
    (hd : d.comp C.τ = d) : ∃ (v : M →* ℂˣ) (l : ZForm M),
    l.comp C.τ = l⁻¹ ∧ v * v.comp C.τ * d = signPoint l := by
  obtain ⟨f, hf⟩ := exists_log d
  obtain ⟨l, hl⟩ := exists_integral (f / f.comp C.τ) (by
    intro m
    rw [MonoidHom.div_apply, MonoidHom.comp_apply, map_div, hf, hf,
      show d (C.τ m) = d m from DFunLike.congr_fun hd m, div_self'])
  let t := halfPoint d f
  have ht : t * t = d := MonoidHom.ext fun m => polarLift_square (hf m)
  have e : t = t.comp C.τ * signPoint l := by
    have h := halfPoint_change d (f.comp C.τ) l
    rw [hl, mul_div_cancel] at h
    rw [show t.comp C.τ = halfPoint d (f.comp C.τ) by unfold t; rw [← halfPoint_comp, hd]]
    exact h
  refine ⟨t⁻¹, l, ?_, ?_⟩
  · apply integral_injective
    rw [integral_comp, map_inv, hl]
    apply MonoidHom.ext
    intro m
    rw [MonoidHom.comp_apply, MonoidHom.inv_apply, MonoidHom.div_apply,
      MonoidHom.div_apply, MonoidHom.comp_apply, MonoidHom.comp_apply, C.involutive, inv_div]
  · change t⁻¹ * (t.comp C.τ)⁻¹ * d = _
    rw [← ht, mul_mul_mul_comm t⁻¹ (t.comp C.τ)⁻¹ t t, inv_mul_cancel t, one_mul ((t.comp C.τ)⁻¹ * t)]
    exact (congrArg ((t.comp C.τ)⁻¹ * ·) e).trans (inv_mul_cancel_left (t.comp C.τ) (signPoint l))

end Characters

/-- The complex subgroup map and the odd generator with the two Weil relations. -/
structure WeilGenerators (G : Type) [Group G] where
  a : ℂˣ →* G
  j : G
  swap : ∀ z, j * a z = a (star z) * j
  square : j * j = a (-1)

namespace WeilGenerators
variable (R : WeilGenerators G)

def value (w : RealWeil) : G := R.a w.complexPart * (if w.parity then R.j else 1)

theorem even (z : ℂˣ) : R.value (ι z) = R.a z := mul_one _

theorem odd (z : ℂˣ) : R.value (ι z * ω) = R.a z * R.j := by
  change R.a (z * 1 * 1) * R.j = _
  rw [mul_one, mul_one]

/-- The homomorphism determined by the generators. -/
def hom : RealWeil →* G := MonoidHom.mk' R.value (by
  intro w v
  obtain ⟨z, rfl | rfl⟩ := weil_cases w <;> obtain ⟨t, rfl | rfl⟩ := weil_cases v
  · rw [← map_mul, even, map_mul, even, even]
  · rw [← mul_assoc, ← map_mul, odd, map_mul, even, odd, mul_assoc]
  · rw [mul_assoc, RealWeil.j_mul_ofComplex, ← mul_assoc, ← map_mul, odd, map_mul,
      odd, even, mul_assoc, mul_assoc, R.swap]
  · rw [← mul_assoc, mul_assoc (ι z) ω, RealWeil.j_mul_ofComplex, ← mul_assoc, ← map_mul,
      mul_assoc, RealWeil.j_sq, ← map_mul, even, map_mul, map_mul, odd, odd,
      ← mul_assoc, mul_assoc (R.a z) R.j, R.swap, ← mul_assoc, mul_assoc _ R.j R.j, R.square])

theorem hom_complex (z : ℂˣ) : R.hom (ι z) = R.a z := R.even z

theorem hom_j : R.hom ω = R.j := by
  change R.a 1 * R.j = _
  rw [map_one, one_mul]

theorem continuous_hom [TopologicalSpace G] [ContinuousMul G] (h : Continuous R.a) :
    Continuous R.hom := by
  have e : Continuous fun b : Bool => if b then R.j else 1 := continuous_of_discreteTopology
  exact (h.comp RealWeil.continuous_complexPart).mul (e.comp RealWeil.continuous_parity)

end WeilGenerators

namespace Characters

/-- Extend an odd representative acting by the given involution when its
square belongs to the torus with an invariant preimage. -/
theorem extend_normalizer [Module.Free ℤ (Additive M)]
    [TopologicalSpace G] [ContinuousMul G] (C : Characters M)
    (u : (M →* ℂˣ) →* G)
    (hu : ∀ f : ℂˣ → (M →* ℂˣ), (∀ m, Continuous fun z => f z m) → Continuous fun z => u (f z))
    (j : G) (hj : ∀ x, j * u x = u (x.comp C.τ) * j)
    (d : M →* ℂˣ) (hd : d.comp C.τ = d) (hs : j * j = u d) :
    ∃ c : RealWeil →* G, Continuous c ∧ (∀ z, c (ι z) ∈ u.range) ∧ c ω * j⁻¹ ∈ u.range := by
  obtain ⟨v, l, hl, he⟩ := C.invariant_square d hd
  let a : ℂˣ →* (M →* ℂˣ) := MonoidHom.mk'
    (fun z => (zPower (Circle.toUnits (phase z))).comp l) (by
      intro z w; apply MonoidHom.ext; intro m
      change Circle.toUnits (phase (z * w)) ^ (l m).toAdd =
        Circle.toUnits (phase z) ^ (l m).toAdd * Circle.toUnits (phase w) ^ (l m).toAdd
      rw [map_mul, map_mul, mul_zpow])
  have hstar : ∀ z, (a z).comp C.τ = a (star z) := by
    intro z
    apply MonoidHom.ext
    intro m
    change Circle.toUnits (phase z) ^ (l (C.τ m)).toAdd =
      Circle.toUnits (phase (star z)) ^ (l m).toAdd
    rw [show l (C.τ m) = (l m)⁻¹ from DFunLike.congr_fun hl m, toAdd_inv, zpow_neg,
      show star z = bar z from Units.ext rfl, phase_bar, map_inv, inv_zpow]
  have hneg : a (-1) = signPoint l := by
    have e : Circle.toUnits (phase (-1)) = -1 := by
      apply Units.ext
      change ((↑(-1 : ℂˣ) : ℂ) / (‖(↑(-1 : ℂˣ) : ℂ)‖ : ℂ)) = (↑(-1 : ℂˣ) : ℂ)
      simp
    change (zPower (Circle.toUnits (phase (-1)))).comp l = _
    rw [e]; rfl
  let R : WeilGenerators G := {
    a := u.comp a
    j := u v * j
    swap := by
      intro z
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, mul_assoc, hj, hstar, ← mul_assoc,
        ← map_mul, mul_comm v, map_mul, mul_assoc]
    square := by
      rw [MonoidHom.comp_apply, hneg, ← he, map_mul, map_mul, ← hs,
        ← mul_assoc, mul_assoc (u v) j, hj, ← mul_assoc, mul_assoc] }
  refine ⟨R.hom, R.continuous_hom (hu a ?_), fun z => ⟨a z, (R.hom_complex z).symm⟩, v, ?_⟩
  · intro m
    have h : Continuous fun z : ℂˣ => Circle.toUnits (phase z) := by
      apply Units.isEmbedding_val₀.continuous_iff.mpr
      change Continuous fun z : ℂˣ => (z : ℂ) / (‖(z : ℂ)‖ : ℂ)
      exact Units.continuous_val.div (Complex.continuous_ofReal.comp Units.continuous_val.norm)
        (fun z => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr z.ne_zero))
    exact h.zpow (l m).toAdd
  · rw [R.hom_j]
    exact (mul_inv_cancel_right (u v) j).symm

end Characters
end Langlands.Endoscopy.GeometricTransfer.RealPhase

import Langlands.Algebra.CentralSimpleTensor
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-! # Self-centralizing subfields of a central division algebra -/

noncomputable section

open scoped TensorProduct
open MulOpposite

namespace Langlands.CentralSimple

universe u v

set_option backward.isDefEq.respectTransparency false

variable {E : Type u} [Field E] {B : Type v} [DivisionRing B] [Algebra E B]
  [FiniteDimensional E B] [Algebra.IsCentral E B]
  {P : Type v} [Field P] [Algebra E P] (ι : P →ₐ[E] B)

/-- The map `p ⊗ b ↦ (x ↦ ι(p) x b)` from `P ⊗ Bᵒᵖ` to the `E`-linear endomorphisms of `B`. -/
def subfieldBimoduleMap : P ⊗[E] Bᵐᵒᵖ →ₐ[E] Module.End E B :=
  (AlgHom.mulLeftRight E B).comp (Algebra.TensorProduct.map ι (AlgHom.id E Bᵐᵒᵖ))

omit [FiniteDimensional E B] [Algebra.IsCentral E B] in
@[simp] theorem subfieldBimoduleMap_tmul (p : P) (b : Bᵐᵒᵖ) (x : B) :
    subfieldBimoduleMap ι (p ⊗ₜ b) x = ι p * x * b.unop := by
  simp [subfieldBimoduleMap]

theorem subfieldBimoduleMap_injective : Function.Injective (subfieldBimoduleMap ι) := by
  have h1 : Function.Injective (AlgHom.mulLeftRight E B) :=
    (envelopingEquiv E B).injective
  have h2 : Function.Injective (Algebra.TensorProduct.map ι (AlgHom.id E Bᵐᵒᵖ)) := by
    have hι : Function.Injective ι.toLinearMap := ι.toRingHom.injective
    have := Module.Flat.rTensor_preserves_injective_linearMap (M := Bᵐᵒᵖ) ι.toLinearMap hι
    have heq : ⇑(Algebra.TensorProduct.map ι (AlgHom.id E Bᵐᵒᵖ)) =
        ⇑(LinearMap.rTensor Bᵐᵒᵖ ι.toLinearMap) := by
      funext t
      induction t using TensorProduct.inductionOn with
      | tmul a b => rfl
      | add s t hs ht => rw [map_add, map_add, hs, ht]
    rw [heq]
    exact this
  exact h1.comp h2

/-- **Self-centralizing subfields are maximal.** Let `B` be a finite-dimensional central
division algebra over a field `E` and `ι : P → B` an `E`-algebra map from a field. If every
element of `B` commuting with `ι(P)` lies in `ι(P)`, then `dim_E B = [P : E]²`. -/
theorem finrank_sq_of_centralizer_le
    (hcent : ∀ x : B, (∀ p : P, ι p * x = x * ι p) → ∃ p : P, ι p = x) :
    Module.finrank E P ^ 2 = Module.finrank E B := by
  classical
  let : Module P B := Module.compHom B ι.toRingHom
  have hsmul (p : P) (x : B) : p • x = ι p * x := rfl
  have : IsScalarTower E P B := ⟨fun e p x => by
    rw [hsmul, hsmul, map_smul, smul_mul_assoc]⟩
  have : SMulCommClass P E B := ⟨fun p e x => by
    rw [hsmul, hsmul, mul_smul_comm]⟩
  have : FiniteDimensional E P := FiniteDimensional.of_injective ι.toLinearMap
    ι.toRingHom.injective
  have : Module.Finite P B := Module.Finite.of_restrictScalars_finite E P B
  set φ := subfieldBimoduleMap ι
  set 𝒜 : Subalgebra E (Module.End E B) := φ.range
  -- the restriction of scalars from `P`-linear to `E`-linear endomorphisms
  let R : (B →ₗ[P] B) →ₗ[E] Module.End E B :=
    { toFun := fun f => f.restrictScalars E
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hR : Function.Injective R := fun f g h => by
    ext x
    exact LinearMap.congr_fun h x
  -- the image of `φ` consists of `P`-linear maps
  have hle : Subalgebra.toSubmodule 𝒜 ≤ LinearMap.range R := by
    rintro _ ⟨t, rfl⟩
    have hlin : ∀ (p : P) (x : B), φ t (ι p * x) = ι p * φ t x := by
      induction t using TensorProduct.inductionOn with
      | tmul a b =>
        intro p x
        simp only [φ, subfieldBimoduleMap_tmul]
        rw [← mul_assoc, ← mul_assoc, ← map_mul, mul_comm a p, map_mul, mul_assoc,
          mul_assoc, mul_assoc]
        simp only [mul_assoc]
      | add s t hs ht => intro p x; simp [hs, ht, mul_add]
    refine ⟨{ toFun := φ t, map_add' := (φ t).map_add, map_smul' := fun p x => ?_ }, rfl⟩
    exact hlin p x
  -- the commutant of `𝒜` acting on `B` is left multiplication by `ι(P)`
  have hρ (b : B) : φ ((1 : P) ⊗ₜ op b) ∈ 𝒜 := ⟨_, rfl⟩
  have hlam (p : P) : φ (p ⊗ₜ (1 : Bᵐᵒᵖ)) ∈ 𝒜 := ⟨_, rfl⟩
  have : IsSimpleModule 𝒜 B := by
    have : Nontrivial (Submodule 𝒜 B) := (Submodule.nontrivial_iff 𝒜).mpr inferInstance
    refine { eq_bot_or_eq_top := fun N => ?_ }
    by_cases hN : N = ⊥
    · exact Or.inl hN
    · right
      obtain ⟨x, hxN, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
      rw [eq_top_iff]
      intro y _
      have hmem := N.smul_mem (⟨_, hρ (x⁻¹ * y)⟩ : 𝒜) hxN
      have heq : ((⟨_, hρ (x⁻¹ * y)⟩ : 𝒜) • x : B) = y := by
        change φ ((1 : P) ⊗ₜ op (x⁻¹ * y)) x = y
        simp [φ, ← mul_assoc, mul_inv_cancel₀ hx0]
      rwa [heq] at hmem
  have hge : LinearMap.range R ≤ Subalgebra.toSubmodule 𝒜 := by
    rintro _ ⟨f, rfl⟩
    have hcomm : ∀ h : Module.End 𝒜 B, ∀ x : B, f (h x) = h (f x) := by
      intro h x
      have hright : ∀ y : B, h y = h 1 * y := by
        intro y
        have := h.map_smul (⟨_, hρ y⟩ : 𝒜) (1 : B)
        change h (φ ((1 : P) ⊗ₜ op y) 1) = φ ((1 : P) ⊗ₜ op y) (h 1) at this
        simpa [φ] using this
      obtain ⟨p₀, hp₀⟩ := hcent (h 1) (fun p => by
        have := h.map_smul (⟨_, hlam p⟩ : 𝒜) (1 : B)
        change h (φ (p ⊗ₜ (1 : Bᵐᵒᵖ)) 1) = φ (p ⊗ₜ (1 : Bᵐᵒᵖ)) (h 1) at this
        simp only [φ, subfieldBimoduleMap_tmul, mul_one, unop_one] at this
        rw [← this, hright])
      rw [hright x, hright (f x), ← hp₀]
      exact f.map_smul p₀ x
    let g : Module.End (Module.End 𝒜 B) B :=
      { toFun := f
        map_add' := f.map_add
        map_smul' := fun h x => hcomm h x }
    let b := Module.finBasis E B
    obtain ⟨r, hr⟩ := jacobson_density (R := 𝒜) (M := B) g (Finset.univ.image b)
    have he : (r : Module.End E B) = f.restrictScalars E := b.ext fun i =>
      (hr (b i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)).symm
    change f.restrictScalars E ∈ 𝒜
    exact he ▸ r.property
  have hrange : Subalgebra.toSubmodule 𝒜 = LinearMap.range R := le_antisymm hle hge
  have hdimA : Module.finrank E (Subalgebra.toSubmodule 𝒜) =
      Module.finrank E P * Module.finrank E B := by
    change Module.finrank E (LinearMap.range φ.toLinearMap) = _
    rw [LinearMap.finrank_range_of_inj (subfieldBimoduleMap_injective ι),
      Module.finrank_tensorProduct, (opLinearEquiv E : B ≃ₗ[E] Bᵐᵒᵖ).finrank_eq.symm]
  have hdimR : Module.finrank E (LinearMap.range R) =
      Module.finrank P B * Module.finrank E B := by
    rw [LinearMap.finrank_range_of_inj hR, Module.finrank_linearMap]
  have htower := Module.finrank_mul_finrank E P B
  have hpos : 0 < Module.finrank E B := Module.finrank_pos
  rw [hrange, hdimR] at hdimA
  have hPq : Module.finrank E P = Module.finrank P B :=
    (Nat.eq_of_mul_eq_mul_right hpos hdimA).symm
  rw [sq, ← htower, hPq]

end Langlands.CentralSimple

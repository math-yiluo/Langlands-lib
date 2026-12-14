import Langlands.Shimura.PEL.HarrisKottwitzVirtualAwayLocalSquare
/-! # Finitely supported rational representatives of a fixed away unit -/

noncomputable section

open scoped TensorProduct NumberField
open Filter Langlands.Global

namespace Langlands.Shimura.PEL.KottwitzPointCount.VirtualAway

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

variable {T S : Type} [Field T] [Field S] [NumberField T] [NumberField S] [Algebra T S]
  (σ : S →ₐ[ℚ] S) (hi : Function.Involutive σ)
  (hT : ∀ s, σ s = s ↔ ∃ t : T, algebraMap T S t = s)


open private patch_units from Langlands.Shimura.PEL.HarrisKottwitzVirtualAwayTransportNorm

private local instance (priority := high) (v : Langlands.Global.FinitePlace ℚ) :
    Algebra ℚ (FiniteCompletion ℚ v) :=
  IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v

variable {p : ℕ}
local notation "Af" => PrimeToFiniteAdeles p
local notation "c" => Algebra.TensorProduct.map (AlgHom.id Af Af) σ
local notation "Fw" w => (FiniteCompletion ℚ (Subtype.val w))

include hi hT in
private theorem exists_local_factor (w : PrimeToFinitePlace p)
    (u : (Af ⊗[ℚ] S)ˣ) (hu : c u.val = u.val) :
    ∃ (b : Tˣ) (z : ((Fw w) ⊗[ℚ] S)ˣ),
      (1 : Fw w) ⊗ₜ[ℚ] algebraMap T S b.val = component w u.val *
        Algebra.TensorProduct.map (AlgHom.id (Fw w) (Fw w)) σ z.val * z.val := by
  obtain ⟨a, ha⟩ := descend_unit σ hi hT u hu
  let j := IsScalarTower.toAlgHom ℚ T S
  let i := Algebra.TensorProduct.map (AlgHom.id (Fw w) (Fw w)) j
  let k := Algebra.TensorProduct.map (AlgHom.id (Fw w) (Fw w)) σ
  have hk (x : (Fw w) ⊗[ℚ] T) : k (i x) = i x := by
    induction x using TensorProduct.inductionOn with
    | tmul r t => exact congrArg (TensorProduct.tmul ℚ r) ((hT _).mpr ⟨t, rfl⟩)
    | add x y hx hy => simp only [map_add, hx, hy]
  obtain ⟨b, z, hz⟩ := exists_local_square w.val (Units.map (component w).toMonoidHom a)
  refine ⟨b, Units.map i.toMonoidHom z, ?_⟩
  change i ((1 : Fw w) ⊗ₜ[ℚ] b.val) = component w u.val * k (i z.val) * i z.val
  rw [hz, map_mul, map_mul, hk, ← ha, component_map]
  rfl

/-- Fixed-field representatives with finite support and a single adelic
unit witnessing the norm comparison in every component. -/
structure Representatives (T : Type) [Field T] [NumberField T] [Algebra T S]
    (u : (Af ⊗[ℚ] S)ˣ) where
  localUnit : PrimeToFinitePlace p → Tˣ
  finite : {w | localUnit w ≠ 1}.Finite
  factor : (Af ⊗[ℚ] S)ˣ
  equation : ∀ w : PrimeToFinitePlace p, component w u.val = component w
    (((1 : Af) ⊗ₜ[ℚ] algebraMap T S (localUnit w).val) * c factor.val * factor.val)

include hi hT in
theorem nonempty_representatives (hp : p ≠ 0) (hne : ∃ t, σ t ≠ t)
    (u : (Af ⊗[ℚ] S)ˣ) (hu : c u.val = u.val) : Nonempty (Representatives σ T u) := by
  classical
  have hv : c (↑u⁻¹) = ↑u⁻¹ := by
    apply u.isUnit.mul_right_cancel
    rw [← hu, ← map_mul, Units.inv_mul, map_one, hu, Units.inv_mul]
  obtain ⟨x, hx⟩ := exists_cofinite_fixed_lift σ hi hT hp hne u⁻¹ hv
  let y := u.val * c x
  let good (w : PrimeToFinitePlace p) := component w y * component w x = 1
  have hg : ∀ᶠ w in cofinite, good w := by
    filter_upwards [hx] with w hw
    unfold good y
    rw [← map_mul, mul_assoc, map_mul, hw, ← map_mul, Units.mul_inv, map_one]
  choose b z hz using fun w : PrimeToFinitePlace p => exists_local_factor σ hi hT w u hu
  let a (w : PrimeToFinitePlace p) := if good w then (1 : Tˣ) else b w
  let t (w : PrimeToFinitePlace p) : ((Fw w) ⊗[ℚ] S)ˣ :=
    if hw : good w then ⟨component w x, component w y, (mul_comm _ _).trans hw, hw⟩ else z w
  obtain ⟨r, hr⟩ := patch_units x y t (hg.mono fun w hw => by simp [t, hw])
  have he (w : PrimeToFinitePlace p) :
      component w ((1 : Af) ⊗ₜ[ℚ] algebraMap T S (a w).val) = component w (u.val * c r.val * r.val) := by
    rw [component_tmul, map_one, map_mul, map_mul, component_map, hr]
    by_cases hw : good w
    · rw [show a w = 1 from ite_eq_left hw, Units.val_one, map_one,
        ← Algebra.TensorProduct.one_def, show (t w).val = component w x by simp [t, hw]]
      unfold good y at hw
      rw [map_mul, component_map] at hw
      exact hw.symm
    · rw [show a w = b w from ite_eq_right hw, show t w = z w from dite_eq_right hw]
      exact hz w
  have hf : ∀ᶠ w in cofinite, a w = 1 := hg.mono fun w hw => ite_eq_left hw
  refine ⟨⟨a, hf, r⁻¹, fun w => ?_⟩⟩
  rw [map_mul, map_mul, he, ← map_mul, ← map_mul]
  have hc : c r.val * c (↑r⁻¹) = 1 := by rw [← map_mul, Units.mul_inv, map_one]
  congr 1
  calc
    u.val = u.val * (c r.val * c (↑r⁻¹)) * (r.val * ↑r⁻¹) := by rw [hc, Units.mul_inv, mul_one, mul_one]
    _ = _ := by ring

end Langlands.Shimura.PEL.KottwitzPointCount.VirtualAway

import Langlands.ClassFieldTheory.Global.CofiniteAdelicQuadraticNorm
import Langlands.Global.PrimeToFiniteAdeleCoordinates

/-! # Prime-to-p adelic representatives of conjugate products -/

noncomputable section

open scoped TensorProduct NumberField
open Filter Langlands.Global Langlands.ClassFieldTheory.Global
open Langlands.Global.PrimeToFiniteAdeleCoordinates

namespace Langlands.Shimura.PEL.KottwitzPointCount.VirtualAway

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

private local instance (priority := high) (v : Langlands.Global.FinitePlace ℚ) :
    Algebra ℚ (FiniteCompletion ℚ v) :=
  IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v

variable {p : ℕ}
local notation "Af" => PrimeToFiniteAdeles p

section Coordinates

variable {B : Type} [Ring B] [Algebra ℚ B]

/-- Evaluation on the adelic coefficient of a tensor, as an algebra homomorphism. -/
def component (w : PrimeToFinitePlace p) : Af ⊗[ℚ] B →ₐ[ℚ] (FiniteCompletion ℚ w.val) ⊗[ℚ] B :=
  Algebra.TensorProduct.map (eval p w) (AlgHom.id ℚ B)

@[simp] theorem component_tmul (w : PrimeToFinitePlace p) (a : Af) (b : B) :
    component w (a ⊗ₜ[ℚ] b) = eval p w a ⊗ₜ[ℚ] b := rfl

private theorem component_eq (w : PrimeToFinitePlace p) (x : Af ⊗[ℚ] B) :
    component w x = evalTensor p w x := by
  induction x using TensorProduct.inductionOn with
  | tmul a b => rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy]

theorem component_map {C : Type} [Ring C] [Algebra ℚ C] (f : B →ₐ[ℚ] C)
    (w : PrimeToFinitePlace p) (x : Af ⊗[ℚ] B) :
    component w (Algebra.TensorProduct.map (AlgHom.id Af Af) f x) =
      Algebra.TensorProduct.map (AlgHom.id ((FiniteCompletion ℚ w.val)) ((FiniteCompletion ℚ w.val))) f (component w x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a b => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

variable [FiniteDimensional ℚ B]

theorem component_ext {x y : Af ⊗[ℚ] B} (h : ∀ w, component w x = component w y) : x = y := by
  apply ext_evalTensor p (Module.finBasis ℚ B)
  intro w
  rw [← component_eq, ← component_eq, h]

private theorem patch_tensor (x : Af ⊗[ℚ] B) (u : ∀ w : PrimeToFinitePlace p, (FiniteCompletion ℚ w.val) ⊗[ℚ] B)
    (h : ∀ᶠ w in cofinite, u w = component w x) :
    ∃ z : Af ⊗[ℚ] B, ∀ w, component w z = u w := by
  let b := Module.finBasis ℚ B
  have hu : EventuallyIntegral p b u := by
    filter_upwards [h, eventuallyIntegral_evalTensor p b x] with w hw hw'
    rw [hw, component_eq]
    exact hw'
  exact ⟨ofCoordinates p b u hu, fun w => (component_eq _ _).trans
    (evalTensor_ofCoordinates p b u hu w)⟩

private theorem patch_units (x y : Af ⊗[ℚ] B)
    (u : ∀ w : PrimeToFinitePlace p, ((FiniteCompletion ℚ w.val) ⊗[ℚ] B)ˣ)
    (h : ∀ᶠ w in cofinite, (u w).val = component w x ∧ (↑(u w)⁻¹) = component w y) :
    ∃ z : (Af ⊗[ℚ] B)ˣ, ∀ w, component w z.val = (u w).val := by
  obtain ⟨z, hz⟩ := patch_tensor x (fun w => (u w).val) (h.mono fun _ hw => hw.1)
  obtain ⟨t, ht⟩ := patch_tensor y (fun w => ↑(u w)⁻¹) (h.mono fun _ hw => hw.2)
  refine ⟨⟨z, t, component_ext fun w => ?_, component_ext fun w => ?_⟩, hz⟩
  · rw [map_mul, hz, ht, Units.mul_inv, map_one]
  · rw [map_mul, hz, ht, Units.inv_mul, map_one]

end Coordinates

variable {T S : Type} [Field T] [Field S] [NumberField T] [NumberField S] [Algebra T S]

private theorem restrict_eq (w : PrimeToFinitePlace p) (x : FiniteAdeles ℚ ⊗[ℚ] T) :
    component w (Algebra.TensorProduct.map (primeToFiniteRestriction p).toAlgHom
      (AlgHom.id ℚ T) x) = FiniteAlgebraAdelicCoordinates.evalTensor w.val x := by
  induction x using TensorProduct.inductionOn with
  | tmul a b => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem cofinite_factor (σ : S →ₐ[ℚ] S) (hi : Function.Involutive σ)
    (hne : ∃ t, σ t ≠ t) (hT : ∀ s, σ s = s ↔ ∃ t : T, algebraMap T S t = s)
    (a : Tˣ) :
    ∃ z : Af ⊗[ℚ] S, ∀ᶠ w : PrimeToFinitePlace p in cofinite,
      component w (Algebra.TensorProduct.map (AlgHom.id Af Af) σ z * z) =
        (1 : (FiniteCompletion ℚ w.val)) ⊗ₜ[ℚ] algebraMap T S a.val := by
  obtain ⟨t, ht⟩ := hne
  let l := σ t - t
  have hl : σ l = -l := by simp [l, hi t]
  obtain ⟨d, hd⟩ := (hT (l ^ 2)).mp (by rw [map_pow, hl, neg_sq])
  have hd0 : d ≠ 0 := by
    intro h
    rw [h, map_zero] at hd
    exact (pow_ne_zero 2 (sub_ne_zero.mpr ht)) hd.symm
  obtain ⟨x, y, hxy⟩ := exists_cofinite_adelicQuadraticNorm_of_field (F := ℚ) d hd0 a
  let r := Algebra.TensorProduct.map (primeToFiniteRestriction p).toAlgHom (AlgHom.id ℚ T)
  let j := IsScalarTower.toAlgHom ℚ T S
  let i := Algebra.TensorProduct.map (AlgHom.id Af Af) j
  let c := Algebra.TensorProduct.map (AlgHom.id Af Af) σ
  have hc (z : Af ⊗[ℚ] T) : c (i z) = i z := by
    induction z using TensorProduct.inductionOn with
    | tmul b u => exact congrArg (TensorProduct.tmul ℚ b) ((hT _).mpr ⟨u, rfl⟩)
    | add x y hx hy => simp only [map_add, hx, hy]
  let l' : Af ⊗[ℚ] S := 1 ⊗ₜ[ℚ] l
  have hcl : c l' = -l' := by
    change (1 : Af) ⊗ₜ[ℚ] σ l = -((1 : Af) ⊗ₜ[ℚ] l)
    rw [hl, TensorProduct.tmul_neg]
  have hid : i (r ((1 : FiniteAdeles ℚ) ⊗ₜ[ℚ] d)) = l' ^ 2 := by
    simp only [i, r, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one]
    change (1 : Af) ⊗ₜ[ℚ] algebraMap T S d = l' ^ 2
    rw [hd, sq, show l' = (1 : Af) ⊗ₜ[ℚ] l from rfl, sq, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul]
  let z := i (r x) + l' * i (r y)
  have hz : c z * z = i (r (x ^ 2 - ((1 : FiniteAdeles ℚ) ⊗ₜ[ℚ] d) * y ^ 2)) := by
    dsimp only [z]
    rw [map_add, map_mul, hc, hc, hcl, map_sub, map_pow, map_mul, map_pow,
      map_sub, map_pow, map_mul, map_pow, hid]
    ring
  refine ⟨z, ?_⟩
  filter_upwards [Subtype.val_injective.tendsto_cofinite.eventually hxy] with w hw
  rw [hz, component_map, restrict_eq, hw]
  rfl

private theorem patch_scalars (u : ∀ w : PrimeToFinitePlace p, (FiniteCompletion ℚ w.val)ˣ)
    (hu : ∀ᶠ w in cofinite, u w = 1) : ∃ a : (Af)ˣ, ∀ w, eval p w a.val = (u w).val := by
  let x : Af := ⟨fun w => (u w).val, hu.mono fun w h => by dsimp only; rw [h]; exact one_mem _⟩
  let y : Af := ⟨fun w => ↑(u w)⁻¹, hu.mono fun w h => by dsimp only; rw [h, inv_one]; exact one_mem _⟩
  refine ⟨⟨x, y, ?_, ?_⟩, fun _ => rfl⟩
  · apply RestrictedProduct.ext
    exact fun w => Units.mul_inv (u w)
  · apply RestrictedProduct.ext
    exact fun w => Units.inv_mul (u w)

/-- Assemble the local conjugate products into a single adelic change of basis and
scalar, replacing the local choices off a finite set by a common norm lift. -/
theorem exists_adelic_factor (σ : S →ₐ[ℚ] S) (hi : Function.Involutive σ)
    (hne : ∃ t, σ t ≠ t) (hT : ∀ s, σ s = s ↔ ∃ t : T, algebraMap T S t = s)
    (a : Tˣ) (b : PrimeToFinitePlace p → S) (hb : ∀ᶠ w in cofinite, b w = 1)
    (h : ∀ w : PrimeToFinitePlace p, ∃ (s : (FiniteCompletion ℚ w.val)ˣ)
        (z : (FiniteCompletion ℚ w.val ⊗[ℚ] S)ˣ),
      (1 : FiniteCompletion ℚ w.val) ⊗ₜ[ℚ] b w = s.val •
        ((1 : FiniteCompletion ℚ w.val) ⊗ₜ[ℚ] algebraMap T S a.val *
          Algebra.TensorProduct.map (AlgHom.id (FiniteCompletion ℚ w.val) (FiniteCompletion ℚ w.val)) σ z.val * z.val)) :
    ∃ (s : (Af)ˣ) (z : (Af ⊗[ℚ] S)ˣ), ∀ w : PrimeToFinitePlace p,
      (1 : FiniteCompletion ℚ w.val) ⊗ₜ[ℚ] b w = eval p w s.val •
        component w ((1 : Af) ⊗ₜ[ℚ] algebraMap T S a.val *
          Algebra.TensorProduct.map (AlgHom.id Af Af) σ z.val * z.val) := by
  classical
  let c := Algebra.TensorProduct.map (AlgHom.id Af Af) σ
  let m := (1 : Af) ⊗ₜ[ℚ] algebraMap T S a.val
  obtain ⟨x, hx⟩ := cofinite_factor (p := p) σ hi hne hT a⁻¹
  let y := m * c x
  let good (w : PrimeToFinitePlace p) := b w = 1 ∧ component w y * component w x = 1
  have hg : ∀ᶠ w in cofinite, good w := by
    filter_upwards [hb, hx] with w hw hw'
    refine ⟨hw, ?_⟩
    unfold y m c
    rw [← map_mul, mul_assoc, map_mul, hw', component_tmul, map_one,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← map_mul, Units.mul_inv, map_one,
      Algebra.TensorProduct.one_def]
  choose s z hz using h
  let u (w : PrimeToFinitePlace p) := if good w then (1 : (FiniteCompletion ℚ w.val)ˣ) else s w
  let t (w : PrimeToFinitePlace p) : (FiniteCompletion ℚ w.val ⊗[ℚ] S)ˣ :=
    if hw : good w then ⟨component w x, component w y, (mul_comm _ _).trans hw.2, hw.2⟩ else z w
  obtain ⟨s', hs'⟩ := patch_scalars u (hg.mono fun w hw => ite_eq_left hw)
  obtain ⟨z', hz'⟩ := patch_units x y t (hg.mono fun w hw => by simp [t, hw])
  refine ⟨s', z', fun w => ?_⟩
  rw [hs', map_mul, map_mul, component_map, hz', component_tmul, map_one]
  by_cases hw : good w
  · rw [show u w = 1 from ite_eq_left hw, Units.val_one, one_smul, hw.1,
      ← Algebra.TensorProduct.one_def, show (t w).val = component w x by simp [t, hw]]
    have he := hw.2
    unfold y m c at he
    rw [map_mul, component_map, component_tmul, map_one] at he
    exact he.symm
  · rw [show u w = s w from ite_eq_right hw, show t w = z w from dite_eq_right hw]
    exact hz w


end Langlands.Shimura.PEL.KottwitzPointCount.VirtualAway

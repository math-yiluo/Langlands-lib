import Langlands.Shimura.PEL.HarrisKottwitzDualPeriod
import Langlands.Shimura.PEL.HarrisKottwitzVirtualFormDescent

/-! # The descended form from a virtual multiplier -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
open VirtualWitt

attribute [local instance] invF invF'

variable {J L S : Type} [Field J] [Field L] [Algebra J L] [AddCommGroup S] [Module L S]
  {σ : L ≃+* L} (F : S ≃ₛₗ[σ.toRingHom] S) (π : S →ₗ[L] S) (r : ℕ)
  (hJ : ∀ a : J, σ^[r] (algebraMap J L a) = algebraMap J L a)
local notation "V" => Module.Dual L S
local notation "D" => fixedDual F π r hJ

/-- Dual Frobenius on the descended space. -/
def fixedF (hc : Function.Commute F π) : D → D := fun f => ⟨_, dualF_mem F π r hJ hc f⟩

variable (hc : Function.Commute F π)
local notation "Φ" => fixedF F π r hJ hc

theorem fixedF_iterate (x : D) (n : ℕ) : ((Φ)^[n] x).val = (dualF F)^[n] x.val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    rfl

theorem fixedF_period (x : D) : ((Φ)^[r] x).val.comp π = x.val := by
  rw [fixedF_iterate]
  exact x.property

theorem fixedF_semilinear (τ : J ≃+* J) (he : ∀ a, algebraMap J L (τ a) = σ (algebraMap J L a))
    (a : J) (x : D) : Φ (a • x) = τ a • Φ x := by
  apply Subtype.ext
  change dualF F (a • x.val) = τ a • dualF F x.val
  rw [← algebraMap_smul L a, ← algebraMap_smul L (τ a), he]
  exact (dualF F).map_smulₛₗ _ _

variable (H : Module.Dual L S →ₗ[L] S) (p : ℕ) (u : L) (d : Lˣ)
  (hF : ∀ f : Module.Dual L S, F (H f) = (p : L) • H (dualF F f))
  (hπ : ∀ f : Module.Dual L S, π (H (f.comp π)) = ((p : L) ^ r * u) • H f)

include hF in
theorem dualF_pairing (x y : V) :
    σ (x (H y)) = (p : L) * dualF F x (H (dualF F y)) := by
  rw [← dualF_eval F x (H y), hF, map_smul, smul_eq_mul]

include hF in
theorem dualF_iterate_pairing (x y : V) :
    σ^[r] (x (H y)) = (p : L) ^ r * (dualF F)^[r] x (H ((dualF F)^[r] y)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, map_mul, map_pow, map_natCast, dualF_pairing F H p hF,
      Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ, mul_assoc]

include hF hπ in
theorem fixedDual_pairing (x y : D) : u * σ^[r] (x.val (H y.val)) = x.val (H y.val) := by
  have hy := hπ ((dualF F)^[r] y.val)
  rw [show ((dualF F)^[r] y.val).comp π = y.val from y.property] at hy
  have hx := DFunLike.congr_fun (show ((dualF F)^[r] x.val).comp π = x.val from x.property) (H y.val)
  rw [LinearMap.comp_apply, hy, map_smul, smul_eq_mul] at hx
  rw [dualF_iterate_pairing F r H p hF, ← mul_assoc, mul_comm u, hx]

/-- A form over the period field with a specified common scaling factor. -/
structure FixedForm (H : V →ₗ[L] S) (d : Lˣ) where
  form : LinearMap.BilinForm J D
  eval : ∀ x y : D, x.val (H y.val) = d.val * algebraMap J L (form x y)

include hF hπ in
theorem nonempty_fixedForm (hfix : ∀ z, σ^[r] z = z → ∃ a : J, algebraMap J L a = z)
    (hd : u * σ^[r] d.val = d.val) : Nonempty (FixedForm F π r hJ H d) := by
  suffices hh : ∀ x y : D, normalized (D).subtype H d x y ∈ (algebraMap J L).range by
    obtain ⟨B,hB⟩ := exists_descended (J := J) («V» := ↥D) (D).subtype H d hh
    exact ⟨⟨B, hB⟩⟩
  intro x y
  apply hfix
  change σ^[r] (x.val (H y.val) / d.val) = _
  have he (n : ℕ) : σ^[n] (x.val (H y.val) / d.val) = σ^[n] (x.val (H y.val)) / σ^[n] d.val := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply', ih, map_div₀]
  have hu : u ≠ 0 := left_ne_zero_of_mul (hd.symm ▸ d.ne_zero : u * σ^[r] d.val ≠ 0)
  rw [he, ← mul_div_mul_left _ _ hu, hd, fixedDual_pairing F π r hJ H p u hF hπ]
  rfl

/-- The factor left after removing the prime from the one-step multiplier. -/
theorem exists_step_factor (hfix : ∀ z, σ^[r] z = z → ∃ a : J, algebraMap J L a = z)
    (hu : σ u = u) (hd : u * σ^[r] d.val = d.val) :
    ∃ c : J, algebraMap J L c = d.val / σ d.val := by
  apply hfix
  have he (n : ℕ) : σ^[n] (d.val / σ d.val) = σ^[n] d.val / σ (σ^[n] d.val) := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply', ih, map_div₀]
  have hn : u ≠ 0 := left_ne_zero_of_mul (hd.symm ▸ d.ne_zero : u * σ^[r] d.val ≠ 0)
  rw [he, ← mul_div_mul_left _ _ hn, ← show σ (u * σ^[r] d.val) = u * σ (σ^[r] d.val) by
    rw [map_mul, hu], hd]

variable {F π r hJ H d} (B : FixedForm F π r hJ H d)

theorem FixedForm.alt (ha : ∀ l : V, l (H l) = 0) : B.form.IsAlt :=
  descended_alt (J := J) («V» := ↥D) (D).subtype H d B.form B.eval ha

theorem FixedForm.perfect [FiniteDimensional J D]
    (hs : Submodule.span L (D : Set V) = ⊤) (hf : Function.Surjective H) : B.form.IsPerfPair := by
  refine descended_perfect (J := J) («V» := ↥D) (D).subtype H d B.form B.eval
    (D).subtype_injective ?_ hf
  rw [show Set.range (D).subtype = (D : Set V) from Subtype.range_coe, hs]

include hF in
theorem FixedForm.step (τ : J ≃+* J) (he : ∀ a, algebraMap J L (τ a) = σ (algebraMap J L a))
    (c : J) (hc' : algebraMap J L c = d.val / σ d.val) (x y : D) :
    ((p : J) * c) * B.form (Φ x) (Φ y) = τ (B.form x y) := by
  apply (algebraMap J L).injective
  rw [map_mul, map_mul, map_natCast, hc', he]
  have hh := dualF_pairing F H p hF x.val y.val
  change σ (x.val (H y.val)) = (p : L) * (Φ x).val (H (Φ y).val) at hh
  rw [B.eval, B.eval, map_mul] at hh
  have hn := (map_ne_zero_iff _ σ.injective).mpr d.ne_zero
  apply mul_left_cancel₀ hn
  rw [hh]
  field_simp

end Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod

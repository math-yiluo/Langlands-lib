import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Ring.Units

/-! # Local square roots and the local retraction onto similitudes in a real Banach algebra

Let `𝔄` be a complete normed real algebra with an involution `τ`: a continuous real linear map
with `τ 1 = 1`, `τ (a b) = τ b τ a` and `τ (τ a) = a`. An element `x` is a *similitude* when
`x τ(x) = c · 1` for a real number `c`.

* `exists_localSqrt`: squaring has a `C^∞` local inverse `q` on an open neighbourhood `V` of `1`,
  with `q 1 = 1`, whose values are units, and which commutes with `τ` on `τ`-fixed elements
  (inverse function theorem, `ContDiffAt.toOpenPartialHomeomorph`).
* `exists_similitudeRetraction`: near a unit similitude `x₀` with nonzero multiplier, for a
  continuous linear functional `ℓ` with `ℓ 1 = 1`, the map
  `r(x) = q(m(x)⁻¹ x τ(x))⁻¹ x`, where `m(x) = ℓ(x τ(x))`, is a `C^∞` retraction of an open
  neighbourhood of `x₀` onto the unit similitudes: `r(x) τ(r(x)) = m(x) · 1`, `r(x)` is a unit,
  and `r(x) = x` for similitudes `x`. The maps `x ↦ r(x)⁻¹` and `x ↦ m(x)⁻¹` are `C^∞` there too.

See `SimilitudeLocalRetraction.md`.
-/

noncomputable section

open scoped ContDiff Topology
open Set

set_option autoImplicit false

namespace Langlands.Shimura.SimilitudeCalculus

variable {𝔄 : Type*} [NormedRing 𝔄] [NormedAlgebra ℝ 𝔄]

/-- The derivative `h ↦ s h + h s` of squaring at `s`. -/
def squareDeriv : 𝔄 →L[ℝ] 𝔄 →L[ℝ] 𝔄 :=
  ContinuousLinearMap.mul ℝ 𝔄 + (ContinuousLinearMap.mul ℝ 𝔄).flip

@[simp] theorem squareDeriv_apply (s h : 𝔄) : squareDeriv s h = s * h + h * s := by
  simp [squareDeriv]

/-- Squaring has derivative `h ↦ s h + h s` at `s`. -/
theorem hasFDerivAt_square (s : 𝔄) :
    HasFDerivAt (fun x : 𝔄 => x * x) (squareDeriv s) s := by
  have h := (hasFDerivAt_id (𝕜 := ℝ) s).mul' (hasFDerivAt_id (𝕜 := ℝ) s)
  convert h using 1 <;> ext v <;> simp

/-- The derivative of squaring at `1` is invertible: it is multiplication by `2`. -/
theorem isUnit_squareDeriv_one : IsUnit (squareDeriv (1 : 𝔄)) := by
  refine ⟨⟨squareDeriv 1, (2⁻¹ : ℝ) • ContinuousLinearMap.id ℝ 𝔄, ?_, ?_⟩, rfl⟩
  · ext v
    change squareDeriv 1 ((2⁻¹ : ℝ) • v) = v
    rw [squareDeriv_apply, one_mul, mul_one, ← add_smul]
    norm_num
  · ext v
    change (2⁻¹ : ℝ) • squareDeriv 1 v = v
    rw [squareDeriv_apply, one_mul, mul_one, ← two_smul ℝ v, smul_smul]
    norm_num

variable [CompleteSpace 𝔄]

/-- **Local square roots.** Squaring has a `C^∞` inverse `q` on an open neighbourhood `V` of `1`,
with `q 1 = 1` and unit values. If `τ` is a continuous anti-multiplicative map fixing `1`, then
`q` commutes with `τ` on the `τ`-fixed elements of `V`. -/
theorem exists_localSqrt (τ : 𝔄 → 𝔄) (hτ : Continuous τ) (hτ1 : τ 1 = 1)
    (hτmul : ∀ a b, τ (a * b) = τ b * τ a) :
    ∃ (V : Set 𝔄) (q : 𝔄 → 𝔄), IsOpen V ∧ (1 : 𝔄) ∈ V ∧ q 1 = 1 ∧ ContDiffOn ℝ ∞ q V ∧
      ∀ y ∈ V, q y * q y = y ∧ IsUnit (q y) ∧ (τ y = y → τ (q y) = q y) := by
  let U : Set 𝔄 := {s | IsUnit (squareDeriv s)}
  have hUo : IsOpen U := by
    have hu : IsOpen {L : 𝔄 →L[ℝ] 𝔄 | IsUnit L} := Units.isOpen
    exact hu.preimage squareDeriv.continuous
  have hsq : ContDiff ℝ ∞ (fun x : 𝔄 => x * x) := contDiff_id.mul contDiff_id
  have hderiv (s : 𝔄) (hs : IsUnit (squareDeriv s)) :
      HasFDerivAt (fun x : 𝔄 => x * x)
        ((ContinuousLinearEquiv.unitsEquiv ℝ 𝔄 hs.unit : 𝔄 ≃L[ℝ] 𝔄) : 𝔄 →L[ℝ] 𝔄) s := by
    have he : ((ContinuousLinearEquiv.unitsEquiv ℝ 𝔄 hs.unit : 𝔄 ≃L[ℝ] 𝔄) : 𝔄 →L[ℝ] 𝔄) =
        squareDeriv s := by
      ext v
      rfl
    rw [he]
    exact hasFDerivAt_square s
  have h1U : (1 : 𝔄) ∈ U := isUnit_squareDeriv_one
  let P := hsq.contDiffAt.toOpenPartialHomeomorph (fun x : 𝔄 => x * x) (hderiv 1 h1U)
    (by simp)
  have hP : ∀ x, P x = x * x := fun _ => rfl
  have h1s : (1 : 𝔄) ∈ P.source :=
    hsq.contDiffAt.mem_toOpenPartialHomeomorph_source (hderiv 1 h1U) (by simp)
  have hP1 : P 1 = 1 := by rw [hP, one_mul]
  have h1t : (1 : 𝔄) ∈ P.target := hP1 ▸ P.map_source h1s
  have hq1 : P.symm 1 = 1 := by
    have h := P.left_inv h1s
    rwa [hP1] at h
  let W : Set 𝔄 := U ∩ {s | IsUnit s} ∩ τ ⁻¹' P.source
  have hWo : IsOpen W := (hUo.inter Units.isOpen).inter (P.open_source.preimage hτ)
  refine ⟨P.target ∩ P.symm ⁻¹' W, P.symm, P.isOpen_inter_preimage_symm hWo, ?_, hq1, ?_, ?_⟩
  · refine ⟨h1t, ?_⟩
    change P.symm 1 ∈ W
    rw [hq1]
    refine ⟨⟨h1U, isUnit_one⟩, ?_⟩
    change τ 1 ∈ P.source
    rw [hτ1]
    exact h1s
  · intro y hy
    exact (P.contDiffAt_symm hy.1 (hderiv _ hy.2.1.1) hsq.contDiffAt).contDiffWithinAt
  · intro y hy
    have hys := P.map_target hy.1
    have hsq_y : P.symm y * P.symm y = y := by
      rw [← hP]
      exact P.right_inv hy.1
    refine ⟨hsq_y, hy.2.1.2, fun hτy => ?_⟩
    apply P.injOn hy.2.2 hys
    rw [hP, hP, ← hτmul, hsq_y, hτy]

/-- **The local retraction onto similitudes.** Let `τ` be a continuous linear involution of `𝔄`
reversing products, `ℓ` a continuous linear functional with `ℓ 1 = 1`, and `x₀` a unit with
`x₀ τ(x₀) = c₀ · 1`, `c₀ ≠ 0`. There are an open neighbourhood `Ω` of `x₀` and a map `r`, `C^∞` on
`Ω` together with `x ↦ r(x)⁻¹` and `x ↦ ℓ(x τ(x))⁻¹`, such that for `x ∈ Ω`: `r(x)` is a unit,
`ℓ(x τ(x)) ≠ 0`, `r(x) τ(r(x)) = ℓ(x τ(x)) · 1`, and `r(x) = x` when `x τ(x)` is a scalar. -/
theorem exists_similitudeRetraction (τ : 𝔄 →L[ℝ] 𝔄) (hτ1 : τ 1 = 1)
    (hτmul : ∀ a b, τ (a * b) = τ b * τ a) (hτinv : ∀ a, τ (τ a) = a)
    (ℓ : 𝔄 →L[ℝ] ℝ) (hℓ : ℓ 1 = 1) {x₀ : 𝔄} (hx₀ : IsUnit x₀) {c₀ : ℝ} (hc₀ : c₀ ≠ 0)
    (hx₀c : x₀ * τ x₀ = algebraMap ℝ 𝔄 c₀) :
    ∃ (Ω : Set 𝔄) (r : 𝔄 → 𝔄), IsOpen Ω ∧ x₀ ∈ Ω ∧ ContDiffOn ℝ ∞ r Ω ∧
      ContDiffOn ℝ ∞ (fun x => Ring.inverse (r x)) Ω ∧
      ContDiffOn ℝ ∞ (fun x => (ℓ (x * τ x))⁻¹) Ω ∧
      ∀ x ∈ Ω, IsUnit (r x) ∧ ℓ (x * τ x) ≠ 0 ∧
        r x * τ (r x) = algebraMap ℝ 𝔄 (ℓ (x * τ x)) ∧
        ∀ c : ℝ, x * τ x = algebraMap ℝ 𝔄 c → r x = x := by
  obtain ⟨V, q, hVo, h1V, hq1, hqs, hq⟩ :=
    exists_localSqrt (τ : 𝔄 → 𝔄) τ.continuous hτ1 hτmul
  let N : 𝔄 → 𝔄 := fun x => x * τ x
  let m : 𝔄 → ℝ := fun x => ℓ (N x)
  let h : 𝔄 → 𝔄 := fun x => (m x)⁻¹ • N x
  let r : 𝔄 → 𝔄 := fun x => Ring.inverse (q (h x)) * x
  have hN : ContDiff ℝ ∞ N := contDiff_id.mul τ.contDiff
  have hm : ContDiff ℝ ∞ m := ℓ.contDiff.comp hN
  let S : Set 𝔄 := {x | IsUnit x} ∩ {x | m x ≠ 0}
  have hSo : IsOpen S := Units.isOpen.inter (isOpen_ne_fun hm.continuous continuous_const)
  have hminv : ContDiffOn ℝ ∞ (fun x => (m x)⁻¹) S :=
    hm.contDiffOn.inv fun x hx => hx.2
  have hh : ContDiffOn ℝ ∞ h S := hminv.smul hN.contDiffOn
  let Ω : Set 𝔄 := S ∩ h ⁻¹' V
  have hΩo : IsOpen Ω := hh.continuousOn.isOpen_inter_preimage hSo hVo
  have hΩS : Ω ⊆ S := inter_subset_left
  have hτN (x : 𝔄) : τ (N x) = N x := by
    change τ (x * τ x) = x * τ x
    rw [hτmul, hτinv]
  have hτh (x : 𝔄) : τ (h x) = h x := by
    change τ ((m x)⁻¹ • N x) = (m x)⁻¹ • N x
    rw [τ.map_smul, hτN]
  have hNh (x : 𝔄) (hx : m x ≠ 0) : N x = m x • h x := by
    change N x = m x • (m x)⁻¹ • N x
    rw [smul_smul, mul_inv_cancel₀ hx, one_smul]
  have hm_scalar (x : 𝔄) (c : ℝ) (hc : N x = algebraMap ℝ 𝔄 c) : m x = c := by
    change ℓ (N x) = c
    rw [hc, Algebra.algebraMap_eq_smul_one, ℓ.map_smul, hℓ, smul_eq_mul, mul_one]
  have hh_scalar (x : 𝔄) (c : ℝ) (hc : N x = algebraMap ℝ 𝔄 c) (hm0 : m x ≠ 0) : h x = 1 := by
    have hmc := hm_scalar x c hc
    change (m x)⁻¹ • N x = 1
    rw [hc, Algebra.algebraMap_eq_smul_one, smul_smul, ← hmc, inv_mul_cancel₀ hm0, one_smul]
  have hqh : ContDiffOn ℝ ∞ (fun x => q (h x)) Ω :=
    hqs.comp (hh.mono hΩS) fun x hx => hx.2
  have hqinv : ContDiffOn ℝ ∞ (fun x => Ring.inverse (q (h x))) Ω := by
    intro x hx
    have hu := (hq (h x) hx.2).2.1
    exact ((contDiffAt_ringInverse ℝ hu.unit).comp_contDiffWithinAt x (hqh x hx))
  have hr : ContDiffOn ℝ ∞ r Ω := hqinv.mul contDiffOn_id
  have hrunit (x : 𝔄) (hx : x ∈ Ω) : IsUnit (r x) :=
    (hq (h x) hx.2).2.1.ringInverse.mul hx.1.1
  refine ⟨Ω, r, hΩo, ?_, hr, ?_, hminv.mono hΩS, ?_⟩
  · have hh0 : h x₀ = 1 := hh_scalar x₀ c₀ hx₀c (by rw [hm_scalar x₀ c₀ hx₀c]; exact hc₀)
    refine ⟨⟨hx₀, ?_⟩, ?_⟩
    · change m x₀ ≠ 0
      rw [hm_scalar x₀ c₀ hx₀c]
      exact hc₀
    · change h x₀ ∈ V
      rw [hh0]
      exact h1V
  · intro x hx
    have hrx : ContDiffWithinAt ℝ ∞ r Ω x := hr x hx
    exact (contDiffAt_ringInverse ℝ (hrunit x hx).unit).comp_contDiffWithinAt (f := r) x hrx
  · intro x hx
    obtain ⟨hsq, hsu, hsτ⟩ := hq (h x) hx.2
    have hs : τ (q (h x)) = q (h x) := hsτ (hτh x)
    set s := q (h x) with hs_def
    have hτs' : τ (Ring.inverse s) = Ring.inverse s := by
      calc τ (Ring.inverse s) = τ (Ring.inverse s) * (s * Ring.inverse s) := by
            rw [Ring.mul_inverse_cancel s hsu, mul_one]
        _ = (τ (Ring.inverse s) * τ s) * Ring.inverse s := by rw [hs, mul_assoc]
        _ = Ring.inverse s := by
            rw [← hτmul, Ring.mul_inverse_cancel s hsu, hτ1, one_mul]
    refine ⟨hrunit x hx, hx.1.2, ?_, ?_⟩
    · change Ring.inverse s * x * τ (Ring.inverse s * x) = algebraMap ℝ 𝔄 (m x)
      rw [hτmul, hτs', mul_assoc, ← mul_assoc x, show x * τ x = N x from rfl, hNh x hx.1.2,
        ← hsq, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, mul_smul_comm, ← mul_assoc,
        ← mul_assoc, Ring.inverse_mul_cancel s hsu, one_mul, Ring.mul_inverse_cancel s hsu]
    · intro c hc
      have hh1 : h x = 1 := hh_scalar x c hc hx.1.2
      change Ring.inverse s * x = x
      rw [hs_def, hh1, hq1, Ring.inverse_one, one_mul]

end Langlands.Shimura.SimilitudeCalculus

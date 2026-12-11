import Langlands.Representation.RealReductive.DiracInequalityStatement

/-!
# The spin representation of `𝔨` on a Clifford module

In the setting of `DiracInequalityStatement`: orthonormal frames `x` of `𝔭` and `y` of `𝔨` for
an invariant symmetric form `B`, and a Clifford family `γ` (`γ_a γ_b + γ_b γ_a = -2δ_ab`).
Write `c(U) = ∑_a B(U, x_a) γ_a`. The spin action `σ(Y) = spinMatrix B x γ Y` satisfies
`[σ(Y), γ_c] = c([Y, x_c])` for every `Y`, and is a representation of `𝔨 = span y`:
`σ([Y, Y']) = [σ(Y), σ(Y')]` (Borel–Wallach 2000, II.6.3).
-/

noncomputable section

namespace Langlands.RealReductive.DiracSpin

open Langlands.RealReductive.Dirac Finset

set_option autoImplicit false

universe u

variable {𝔤 : Type u} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
variable {m l N : ℕ} {B : LinearMap.BilinForm ℝ 𝔤} {x : Fin m → 𝔤} {y : Fin l → 𝔤}
  {γ : Fin m → Matrix (Fin N) (Fin N) ℂ}

/-- The Clifford image `c(U) = ∑_a B(U, x_a) γ_a`. -/
def cliff (B : LinearMap.BilinForm ℝ 𝔤) (x : Fin m → 𝔤) (γ : Fin m → Matrix (Fin N) (Fin N) ℂ)
    (U : 𝔤) : Matrix (Fin N) (Fin N) ℂ :=
  ∑ a, ((B U (x a) : ℝ) : ℂ) • γ a

/-- `B([Y, U], V) = -B([Y, V], U)`. -/
theorem cartan_antisymm (hB : IsCartanFrame B x y) (Y U V : 𝔤) :
    B ⁅Y, U⁆ V = -B ⁅Y, V⁆ U := by
  rw [← lie_skew Y U, map_neg, LinearMap.neg_apply, hB.invariant, hB.symm]

/-- The commutator of matrices `γ_b γ_a` and `γ_c`. -/
theorem clifford_comm_mul (hγ : IsCliffordFamily γ) (a b c : Fin m) :
    γ b * γ a * γ c - γ c * (γ b * γ a) =
      (if b = c then (2 : ℂ) else 0) • γ a - (if a = c then (2 : ℂ) else 0) • γ b := by
  have h1 := hγ.anticomm a c
  have h2 := hγ.anticomm b c
  have e1 : γ a * γ c = -(γ c * γ a) + (if a = c then (-2 : ℂ) else 0) • 1 := by
    rw [← h1]; abel
  have e2 : γ c * γ b = -(γ b * γ c) + (if b = c then (-2 : ℂ) else 0) • 1 := by
    rw [← h2]; abel
  calc γ b * γ a * γ c - γ c * (γ b * γ a)
      = γ b * (γ a * γ c) - (γ c * γ b) * γ a := by noncomm_ring
    _ = γ b * (-(γ c * γ a) + (if a = c then (-2 : ℂ) else 0) • 1) -
          (-(γ b * γ c) + (if b = c then (-2 : ℂ) else 0) • 1) * γ a := by rw [e1, e2]
    _ = (if b = c then (2 : ℂ) else 0) • γ a - (if a = c then (2 : ℂ) else 0) • γ b := by
          split_ifs <;> simp [mul_add, add_mul, mul_neg, neg_mul, Matrix.mul_assoc]; (try abel)

/-- **`σ` lifts `ad`.** `[σ(Y), γ_c] = c([Y, x_c])`. -/
theorem spinMatrix_comm (hB : IsCartanFrame B x y) (hγ : IsCliffordFamily γ) (Y : 𝔤)
    (c : Fin m) :
    spinMatrix B x γ Y * γ c - γ c * spinMatrix B x γ Y = cliff B x γ ⁅Y, x c⁆ := by
  set Bc : Fin m → Fin m → ℂ := fun a b => ((B ⁅Y, x a⁆ (x b) : ℝ) : ℂ) with hBc
  have hL : ∀ M : Matrix (Fin N) (Fin N) ℂ, M * γ c - γ c * M =
      (LinearMap.mulRight ℂ (γ c) - LinearMap.mulLeft ℂ (γ c)) M := fun M => rfl
  rw [hL, spinMatrix, map_smul]
  simp only [map_sum, map_smul, LinearMap.sub_apply, LinearMap.mulRight_apply,
    LinearMap.mulLeft_apply, clifford_comm_mul hγ, smul_sub, Finset.sum_sub_distrib]
  have e1 : ∑ a, ∑ b, ((B ⁅Y, x a⁆ (x b) : ℝ) : ℂ) • (if b = c then (2 : ℂ) else 0) • γ a =
      ∑ a, (2 * Bc a c) • γ a := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single c]
    · simp [hBc, smul_smul, mul_comm]
    · intro b _ hbc; simp [hbc]
    · intro h; exact absurd (Finset.mem_univ c) h
  have e2 : ∑ a, ∑ b, ((B ⁅Y, x a⁆ (x b) : ℝ) : ℂ) • (if a = c then (2 : ℂ) else 0) • γ b =
      ∑ b, (2 * Bc c b) • γ b := by
    rw [Finset.sum_eq_single c]
    · refine Finset.sum_congr rfl fun b _ => ?_
      simp [hBc, smul_smul, mul_comm]
    · intro a _ hac; simp [hac]
    · intro h; exact absurd (Finset.mem_univ c) h
  rw [e1, e2, cliff, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [hBc]
  rw [cartan_antisymm hB Y (x a) (x c)]
  push_cast
  module

/-- `ad` of `𝔨` preserves `𝔭`. -/
theorem lie_mem_span_x (hB : IsCartanFrame B x y) {Y : 𝔤}
    (hY : Y ∈ Submodule.span ℝ (Set.range y)) (a : Fin m) :
    ⁅Y, x a⁆ ∈ Submodule.span ℝ (Set.range x) := by
  induction hY using Submodule.span_induction with
  | mem z hz => obtain ⟨i, rfl⟩ := hz; exact hB.bracket_kp i a
  | zero => rw [zero_lie]; exact Submodule.zero_mem _
  | add u v _ _ hu hv => rw [add_lie]; exact Submodule.add_mem _ hu hv
  | smul r u _ hu => rw [smul_lie]; exact Submodule.smul_mem _ r hu

/-- Expansion along the frame of `𝔭`. -/
theorem expand_lie (hB : IsCartanFrame B x y) {U : 𝔤}
    (hU : U ∈ Submodule.span ℝ (Set.range x)) (Y : 𝔤) (F : Fin m) :
    B ⁅Y, U⁆ (x F) = ∑ E, B U (x E) * B ⁅Y, x E⁆ (x F) := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hU
  have hc : ∀ E, B (∑ i, c i • x i) (x E) = c E := by
    intro E
    simp [LinearMap.sum_apply, hB.orthonormal_p]
  rw [Finset.sum_congr rfl (fun E _ => by rw [hc E] :
    ∀ E ∈ Finset.univ, B (∑ i, c i • x i) (x E) * B ⁅Y, x E⁆ (x F) = c E * B ⁅Y, x E⁆ (x F))]
  simp only [lie_sum, lie_smul, map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul]

/-- The coefficient identity behind `σ([Y, Y']) = [σ(Y), σ(Y')]`. -/
theorem coeff_identity (hB : IsCartanFrame B x y) (Y : 𝔤) {Y' : 𝔤}
    (hY' : Y' ∈ Submodule.span ℝ (Set.range y)) (D F : Fin m) :
    (∑ E, B ⁅Y', x D⁆ (x E) * B ⁅Y, x E⁆ (x F)) +
        (∑ E, B ⁅Y', x E⁆ (x F) * B ⁅Y, x E⁆ (x D)) =
      B ⁅⁅Y, Y'⁆, x D⁆ (x F) := by
  have h1 := expand_lie hB (lie_mem_span_x hB hY' D) Y F
  have h2 := expand_lie hB (lie_mem_span_x hB hY' F) Y D
  have h2' : ∑ E, B ⁅Y', x E⁆ (x F) * B ⁅Y, x E⁆ (x D) =
      -∑ E, B ⁅Y', x F⁆ (x E) * B ⁅Y, x E⁆ (x D) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun E _ => ?_
    rw [cartan_antisymm hB Y' (x E) (x F)]
    ring
  rw [h2', ← h1, ← h2, lie_lie, map_sub, LinearMap.sub_apply, cartan_antisymm hB Y ⁅Y', x F⁆ (x D),
    hB.symm ⁅Y, x D⁆, cartan_antisymm hB Y' (x F) ⁅Y, x D⁆]
  ring

/-- **The spin action is a representation of `𝔨`.** -/
theorem spinMatrix_lie (hB : IsCartanFrame B x y) (hγ : IsCliffordFamily γ) (Y : 𝔤) {Y' : 𝔤}
    (hY' : Y' ∈ Submodule.span ℝ (Set.range y)) :
    spinMatrix B x γ ⁅Y, Y'⁆ =
      spinMatrix B x γ Y * spinMatrix B x γ Y' - spinMatrix B x γ Y' * spinMatrix B x γ Y := by
  set σ := spinMatrix B x γ Y with hσ
  have hL : ∀ M : Matrix (Fin N) (Fin N) ℂ, σ * M - M * σ =
      (LinearMap.mulLeft ℂ σ - LinearMap.mulRight ℂ σ) M := fun M => rfl
  have hprod : ∀ d e : Fin m, σ * (γ e * γ d) - γ e * γ d * σ =
      ∑ f, ((B ⁅Y, x e⁆ (x f) : ℝ) : ℂ) • (γ f * γ d) +
        ∑ f, ((B ⁅Y, x d⁆ (x f) : ℝ) : ℂ) • (γ e * γ f) := by
    intro d e
    have he := spinMatrix_comm hB hγ Y e
    have hd := spinMatrix_comm hB hγ Y d
    rw [← hσ] at he hd
    have : σ * (γ e * γ d) - γ e * γ d * σ =
        (σ * γ e - γ e * σ) * γ d + γ e * (σ * γ d - γ d * σ) := by noncomm_ring
    rw [this, he, hd, cliff, cliff, Finset.sum_mul, Finset.mul_sum]
    simp only [Matrix.smul_mul, Matrix.mul_smul]
  rw [hL]
  simp only [spinMatrix, map_smul, map_sum]
  congr 1
  simp only [LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
    hprod, smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
  -- the coefficient identity
  have hc : ∀ a b : Fin m, ((B ⁅⁅Y, Y'⁆, x a⁆ (x b) : ℝ) : ℂ) =
      ∑ E, ((B ⁅Y', x a⁆ (x E) : ℝ) : ℂ) * ((B ⁅Y, x E⁆ (x b) : ℝ) : ℂ) +
        ∑ E, ((B ⁅Y', x E⁆ (x b) : ℝ) : ℂ) * ((B ⁅Y, x E⁆ (x a) : ℝ) : ℂ) := by
    intro a b
    rw [← coeff_identity hB Y hY' a b]
    push_cast
    rfl
  simp only [hc, add_smul, Finset.sum_smul, Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
  · conv_lhs => enter [2, E]; rw [Finset.sum_comm]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    conv_lhs => rw [Finset.sum_comm]

end Langlands.RealReductive.DiracSpin

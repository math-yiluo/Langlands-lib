import Langlands.Global.AdelicRelativeSplitPointLift
import Langlands.Global.AdelicRelativeSplitChamberIntegral
import Langlands.Global.AdelicExponentPolynomialIntegral

/-! # Split orbits with negative exponents on a chamber of the relative split component

Let `I ≤ Q` be standard indices, `b` a point of the relative positive split component of
`P_I ∩ M_Q` with coroot coordinates `y`, relative split vector `v(y)` and root coordinates
`t_β = β(v(y))`, and `x_b` a point of the positive split component `A_I` with the image of `b` in
`G(𝔸)`. For functions `ℓ_j(a) = ∑_k a^{λ_k} p_{jk}(H_I(a))` on `A_I` with polynomials of degree
at most `n` and exponents with `|x^{λ_k}| = |x^{ρ_I}| e^{∑_β d_{kβ} β(v)}`, `d_{kβ} < 0`, this
module proves
`∑_j |ℓ_j(x_b)| ≤ |x_b^{ρ_I}| (1 + ∑_α |y_α|)^n e^{∑_β D_β t_β} G(M)` whenever `t_β ≥ −M` for all
`β`, with `D_β < 0` (`StandardParabolicFamily.exists_sum_norm_le_of_mem_splitOrbitSpace`),
together with the elementary inequalities used with it. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global

/-- A polynomial function of degree at most `n` on a real vector space, composed with a linear
map from `ℝ^κ`, is bounded by a constant times `(1 + ∑_α |y_α|)^n`. -/
theorem exists_norm_le_of_mem_polynomialFunctions {κ : Type*} [Fintype κ] {n : ℕ}
    {p : (κ → ℝ) → ℂ} (hp : p ∈ polynomialFunctions (κ → ℝ) n) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y, ‖p y‖ ≤ B * (1 + ∑ α, |y α|) ^ n := by
  classical
  unfold polynomialFunctions at hp
  induction hp using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨k, hk, ℓ, rfl⟩ := hf
    have hlin (j : Fin k) (y : κ → ℝ) : |ℓ j y| ≤
        (∑ α, |ℓ j (fun α' => if α = α' then 1 else 0)|) * (1 + ∑ α, |y α|) := by
      rw [LinearMap.pi_apply_eq_sum_univ (ℓ j) y]
      have hY : (0 : ℝ) ≤ ∑ α, |y α| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      calc |∑ α, y α • ℓ j (fun α' => if α = α' then 1 else 0)|
          ≤ ∑ α, |y α • ℓ j (fun α' => if α = α' then 1 else 0)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ α, (1 + ∑ α, |y α|) * |ℓ j (fun α' => if α = α' then 1 else 0)| := by
            refine Finset.sum_le_sum fun α _ => ?_
            rw [smul_eq_mul, abs_mul]
            refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
            have h1 : |y α| ≤ ∑ α, |y α| :=
              Finset.single_le_sum (f := fun α => |y α|) (fun _ _ => abs_nonneg _)
                (Finset.mem_univ α)
            linarith
        _ = (∑ α, |ℓ j (fun α' => if α = α' then 1 else 0)|) * (1 + ∑ α, |y α|) := by
            rw [← Finset.mul_sum, mul_comm]
    refine ⟨∏ j, ∑ α, |ℓ j (fun α' => if α = α' then 1 else 0)|,
      Finset.prod_nonneg fun j _ => Finset.sum_nonneg fun α _ => abs_nonneg _, fun y => ?_⟩
    have hs : (1 : ℝ) ≤ 1 + ∑ α, |y α| := by
      linarith [Finset.sum_nonneg fun (α : κ) (_ : α ∈ Finset.univ) => abs_nonneg (y α)]
    calc ‖∏ j, ((ℓ j y : ℝ) : ℂ)‖ = ∏ j, |ℓ j y| := by
          rw [norm_prod]
          exact Finset.prod_congr rfl fun j _ => by rw [Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ∏ j, (∑ α, |ℓ j (fun α' => if α = α' then 1 else 0)|) * (1 + ∑ α, |y α|) :=
          Finset.prod_le_prod₀ (fun j _ => abs_nonneg _) fun j _ => hlin j y
      _ = (∏ j, ∑ α, |ℓ j (fun α' => if α = α' then 1 else 0)|) * (1 + ∑ α, |y α|) ^ k := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ (∏ j, ∑ α, |ℓ j (fun α' => if α = α' then 1 else 0)|) * (1 + ∑ α, |y α|) ^ n :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs hk)
            (Finset.prod_nonneg fun j _ => Finset.sum_nonneg fun α _ => abs_nonneg _)
  | zero => exact ⟨0, le_rfl, fun y => by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨B₁, hB₁, h₁⟩ := hf
    obtain ⟨B₂, hB₂, h₂⟩ := hg
    refine ⟨B₁ + B₂, add_nonneg hB₁ hB₂, fun y => ?_⟩
    calc ‖(f + g) y‖ ≤ ‖f y‖ + ‖g y‖ := norm_add_le _ _
      _ ≤ B₁ * (1 + ∑ α, |y α|) ^ n + B₂ * (1 + ∑ α, |y α|) ^ n := add_le_add (h₁ y) (h₂ y)
      _ = (B₁ + B₂) * (1 + ∑ α, |y α|) ^ n := by ring
  | smul c f _ hf =>
    obtain ⟨B, hB, h⟩ := hf
    refine ⟨‖c‖ * B, mul_nonneg (norm_nonneg _) hB, fun y => ?_⟩
    rw [Pi.smul_apply, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h y) (norm_nonneg _)

/-- A finite family of negative real numbers has a negative upper bound. -/
theorem exists_neg_forall_le {Ix : Type*} [Finite Ix] (f : Ix → ℝ) (hf : ∀ i, f i < 0) :
    ∃ D : ℝ, D < 0 ∧ ∀ i, f i ≤ D := by
  rcases isEmpty_or_nonempty Ix with h | h
  · exact ⟨-1, by norm_num, fun i => isEmptyElim i⟩
  · obtain ⟨i₀, hi₀⟩ := Finite.exists_max f
    exact ⟨f i₀, hf i₀, hi₀⟩

/-- **Sums of exponentials on a chamber.** Let `t_β ≥ −M` and `d_{lβ} ≤ D_β`. If
`a_j ≤ ∑_l h e^{∑_β d_{lβ} t_β} B_{jl} Y` for all `j`, with `h, Y, B_{jl} ≥ 0`, then
`∑_j a_j ≤ h Y e^{∑_β D_β t_β} ∑_{j,l} B_{jl} e^{∑_β (D_β − d_{lβ}) M}`:
`d t ≤ D t + (D − d) M` for `t ≥ −M` and `d ≤ D`. -/
theorem sum_le_of_chamber_orbit {κ : Type*} [Fintype κ] {m k : ℕ} {t : κ → ℝ} (M₀ : ℝ)
    (ht : ∀ β, -M₀ ≤ t β) (d : Fin k → κ → ℝ) (D : κ → ℝ) (hD : ∀ l β, d l β ≤ D β)
    (Bg : Fin m → Fin k → ℝ) (hBg : ∀ j l, 0 ≤ Bg j l) (h Yn : ℝ) (hh : 0 ≤ h) (hYn : 0 ≤ Yn)
    (a : Fin m → ℝ)
    (ha : ∀ j, a j ≤ ∑ l, h * Real.exp (∑ β, d l β * t β) * (Bg j l * Yn)) :
    ∑ j, a j ≤ h * Yn * Real.exp (∑ β, D β * t β) *
      ∑ j, ∑ l, Bg j l * Real.exp (∑ β, (D β - d l β) * M₀) := by
  have hexp : ∀ l, Real.exp (∑ β, d l β * t β) ≤
      Real.exp (∑ β, (D β - d l β) * M₀) * Real.exp (∑ β, D β * t β) := by
    intro l
    rw [← Real.exp_add, Real.exp_le_exp, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun β _ => ?_
    nlinarith [mul_nonneg (sub_nonneg.mpr (hD l β)) (by linarith [ht β] : (0 : ℝ) ≤ M₀ + t β)]
  calc ∑ j, a j ≤ ∑ j, ∑ l, h * Real.exp (∑ β, d l β * t β) * (Bg j l * Yn) :=
        Finset.sum_le_sum fun j _ => ha j
    _ ≤ ∑ j, ∑ l, h * (Real.exp (∑ β, (D β - d l β) * M₀) * Real.exp (∑ β, D β * t β)) *
          (Bg j l * Yn) := by
        refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => ?_
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hexp l) hh)
          (mul_nonneg (hBg j l) hYn)
    _ = h * Yn * Real.exp (∑ β, D β * t β) *
          ∑ j, ∑ l, Bg j l * Real.exp (∑ β, (D β - d l β) * M₀) := by
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
        ring

/-- **The product of the factors of the chart estimate.** If
`A ≤ B₁ Θ₁ e^{r₁ σ} e^{−n Λ}`, `B ≤ B₂ Θ₂ e^{r₂ σ}`, `X ≤ R` and
`e^{(r₁ + r₂) σ − n Λ} ≤ C' δ s`, then `A B X ≤ B₁ B₂ C' (R Θ₁ Θ₂) δ s`. -/
theorem chart_product_le_of_interpolation {A B X B₁ B₂ Θ₁ Θ₂ r₁ r₂ σ Λ R C' δ s : ℝ} {n : ℕ}
    (hA : A ≤ B₁ * Θ₁ * Real.exp (r₁ * σ) * Real.exp (-(n : ℝ) * Λ))
    (hB : B ≤ B₂ * Θ₂ * Real.exp (r₂ * σ) * Real.exp (-((0 : ℕ) : ℝ) * Λ))
    (hX : X ≤ R) (hL : Real.exp ((r₁ + r₂) * σ - n * Λ) ≤ C' * δ * s)
    (hB0 : 0 ≤ B) (hX0 : 0 ≤ X) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hΘ₁ : 0 ≤ Θ₁) (hΘ₂ : 0 ≤ Θ₂) :
    A * B * X ≤ B₁ * B₂ * C' * (R * (Θ₁ * Θ₂)) * δ * s := by
  have hR0 : 0 ≤ R := hX0.trans hX
  have hR1 : 0 ≤ B₁ * Θ₁ * Real.exp (r₁ * σ) * Real.exp (-(n : ℝ) * Λ) :=
    mul_nonneg (mul_nonneg (mul_nonneg hB₁ hΘ₁) (Real.exp_pos _).le) (Real.exp_pos _).le
  have hR2 : 0 ≤ B₂ * Θ₂ * Real.exp (r₂ * σ) * Real.exp (-((0 : ℕ) : ℝ) * Λ) :=
    mul_nonneg (mul_nonneg (mul_nonneg hB₂ hΘ₂) (Real.exp_pos _).le) (Real.exp_pos _).le
  have h1 : A * B * X ≤ B₁ * Θ₁ * Real.exp (r₁ * σ) * Real.exp (-(n : ℝ) * Λ) *
      (B₂ * Θ₂ * Real.exp (r₂ * σ) * Real.exp (-((0 : ℕ) : ℝ) * Λ)) * R :=
    mul_le_mul (mul_le_mul hA hB hB0 hR1) hX hX0 (mul_nonneg hR1 hR2)
  have hexp : Real.exp (r₁ * σ) * Real.exp (-(n : ℝ) * Λ) *
      (Real.exp (r₂ * σ) * Real.exp (-((0 : ℕ) : ℝ) * Λ)) =
      Real.exp ((r₁ + r₂) * σ - n * Λ) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    push_cast
    ring
  have hP : 0 ≤ B₁ * B₂ * (R * (Θ₁ * Θ₂)) :=
    mul_nonneg (mul_nonneg hB₁ hB₂) (mul_nonneg hR0 (mul_nonneg hΘ₁ hΘ₂))
  calc A * B * X ≤ B₁ * Θ₁ * Real.exp (r₁ * σ) * Real.exp (-(n : ℝ) * Λ) *
        (B₂ * Θ₂ * Real.exp (r₂ * σ) * Real.exp (-((0 : ℕ) : ℝ) * Λ)) * R := h1
    _ = B₁ * B₂ * (R * (Θ₁ * Θ₂)) * Real.exp ((r₁ + r₂) * σ - n * Λ) := by
        rw [← hexp]
        ring
    _ ≤ B₁ * B₂ * (R * (Θ₁ * Θ₂)) * (C' * δ * s) := mul_le_mul_of_nonneg_left hL hP
    _ = B₁ * B₂ * C' * (R * (Θ₁ * Θ₂)) * δ * s := by ring

/-- **The modular density absorbs the half-moduli.** If `h² ρ = 1`,
`Θ₁ ≤ h Y₁ E₁ G₁` and `Θ₂ ≤ h Y₂ E₂ G₂`, then `ρ Θ₁ Θ₂ ≤ G₁ G₂ E₁ E₂ Y₁ Y₂`. -/
theorem density_mul_le {ρ h Θ₁ Θ₂ Y₁ Y₂ E₁ E₂ G₁ G₂ : ℝ} (hρ : h ^ 2 * ρ = 1) (hρ0 : 0 ≤ ρ)
    (h₁ : Θ₁ ≤ h * Y₁ * E₁ * G₁) (h₂ : Θ₂ ≤ h * Y₂ * E₂ * G₂) (hΘ₁ : 0 ≤ Θ₁) (hΘ₂ : 0 ≤ Θ₂) :
    ρ * (Θ₁ * Θ₂) ≤ G₁ * G₂ * (E₁ * E₂) * (Y₁ * Y₂) := by
  have h3 : Θ₁ * Θ₂ ≤ h * Y₁ * E₁ * G₁ * (h * Y₂ * E₂ * G₂) :=
    mul_le_mul h₁ h₂ hΘ₂ (hΘ₁.trans h₁)
  calc ρ * (Θ₁ * Θ₂) ≤ ρ * (h * Y₁ * E₁ * G₁ * (h * Y₂ * E₂ * G₂)) :=
        mul_le_mul_of_nonneg_left h3 hρ0
    _ = h ^ 2 * ρ * (G₁ * G₂ * (E₁ * E₂) * (Y₁ * Y₂)) := by ring
    _ = G₁ * G₂ * (E₁ * E₂) * (Y₁ * Y₂) := by rw [hρ, one_mul]

/-- **The integrand of the chamber integral.** Under the hypotheses of `density_mul_le` with
`Y_i = Y^{n_i}` and `E_i = e^{∑_β D_{iβ} t_β}`,
`ρ C e^E e^S Θ₁ Θ₂ ≤ C e^E G₁ G₂ e^{∑_β (D_{1β} + D_{2β}) t_β + S} Y^{n₁ + n₂}`. -/
theorem density_mul_chart_le {κ : Type*} [Fintype κ] {ρ h Θ₁ Θ₂ C E S Yb G₁ G₂ : ℝ}
    {n₁ n₂ : ℕ} (D₁ D₂ t : κ → ℝ) (hρ : h ^ 2 * ρ = 1) (hρ0 : 0 ≤ ρ) (hC : 0 ≤ C)
    (h₁ : Θ₁ ≤ h * Yb ^ n₁ * Real.exp (∑ β, D₁ β * t β) * G₁)
    (h₂ : Θ₂ ≤ h * Yb ^ n₂ * Real.exp (∑ β, D₂ β * t β) * G₂) (hΘ₁ : 0 ≤ Θ₁) (hΘ₂ : 0 ≤ Θ₂) :
    ρ * (C * (Real.exp E * Real.exp S * (Θ₁ * Θ₂))) ≤
      C * Real.exp E * (G₁ * G₂) * Real.exp (∑ β, (D₁ β + D₂ β) * t β + S) * Yb ^ (n₁ + n₂) := by
  have h3 := density_mul_le hρ hρ0 h₁ h₂ hΘ₁ hΘ₂
  have hexp : Real.exp (∑ β, (D₁ β + D₂ β) * t β + S) =
      Real.exp (∑ β, D₁ β * t β) * Real.exp (∑ β, D₂ β * t β) * Real.exp S := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    rw [← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun β _ => add_mul _ _ _
  have hCE : 0 ≤ C * (Real.exp E * Real.exp S) :=
    mul_nonneg hC (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  calc ρ * (C * (Real.exp E * Real.exp S * (Θ₁ * Θ₂)))
      = C * (Real.exp E * Real.exp S) * (ρ * (Θ₁ * Θ₂)) := by ring
    _ ≤ C * (Real.exp E * Real.exp S) * (G₁ * G₂ *
          (Real.exp (∑ β, D₁ β * t β) * Real.exp (∑ β, D₂ β * t β)) * (Yb ^ n₁ * Yb ^ n₂)) :=
        mul_le_mul_of_nonneg_left h3 hCE
    _ = C * Real.exp E * (G₁ * G₂) * Real.exp (∑ β, (D₁ β + D₂ β) * t β + S) *
          Yb ^ (n₁ + n₂) := by
        rw [hexp, pow_add]
        ring

namespace StandardParabolicFamily

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace AdelicGroupPoints
  PositiveRealTorus

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G)

/-- The logarithm of a point of `P_J(𝔸)` with the same image in `G(𝔸)` as a point of the maximal
split torus whose logarithm is the functional of a real cocharacter `v` is the image of `v` in
`𝔞_J`. -/
theorem characterLog_eq_splitDual_of_torusPoint (J : StandardIndex F G fam.i fam.ν)
    (x : AdelicGroupPoints F (fam.P J)) (t : AdelicGroupPoints F fam.T.toGrp)
    (v : V fam.T) (ht : characterLog F fam.T.toGrp t = cocharacterFunctional v)
    (hx : map F (fam.P J) G (fam.p J) x = map F fam.T.toGrp G fam.i t) :
    characterLog F (fam.P J) x = fam.splitDual J v := by
  let : IsClosedImmersion (fam.p J).hom.hom.left := fam.isClosedImmersion_p J
  let j := fam.torus J ≫ fam.l J
  have he : map F (fam.P J) G (fam.p J) (map F fam.T.toGrp (fam.P J) j t) =
      map F (fam.P J) G (fam.p J) x := by
    rw [← map_comp_apply_of_hom, Category.assoc, fam.torus_comp, hx]
  rw [← (isClosedEmbedding_map F (fam.P J) G (fam.p J)).injective he, characterLog_map, ht]
  apply AddMonoidHom.ext
  intro χ
  rfl

omit [NumberField F] in
/-- The relative simple roots of `P_J` are the simple roots outside `Δ_0^J`. -/
private theorem mem_relativeSimpleRoots_iff (J : StandardIndex F G fam.i fam.ν)
    (β : characterLattice fam.T) :
    β ∈ fam.relativeSimpleRoots J ↔ β ∈ simpleRelativeRoots fam.i fam.ν ∧ β ∉ J.val := by
  classical
  unfold relativeSimpleRoots
  exact Finset.mem_filter.trans (and_congr (ArthurTruncation.mem_simpleFinset _ _) Iff.rfl)

variable {I Q : StandardIndex F G fam.i fam.ν} (hIQ : I ≤ Q)

local instance outerLeviAffineHom'' : IsAffineHom (fam.M Q).X.hom :=
  (fam.isCompatible Q).levi.isConnectedReductive.isAffineHom

local notation "low" => fam.intrinsicStandardFamily Q
local notation "L" => fam.intrinsicStandardIndex Q I hIQ

set_option maxHeartbeats 1600000 in
/-- **Interpolating functions on a chamber of the relative split component.** Let `I ≤ Q`, let
`λ_1, …, λ_k` be parameters of `P_I` with
`|x^{λ_l}| = |x^{ρ_I}| e^{∑_{α ∈ Δ_0^Q ∖ Δ_0^I} d_{lα} α(v)}`, `d_{lα} < 0`, at the points `x` of
`P_I(𝔸)` with the image of a point of the maximal split torus with logarithm `v ∈ 𝔞_I`, and let
`ℓ_1, …, ℓ_m` be functions on `A_I` of the form `∑_l a^{λ_l} p_{jl}(H_I(a))` with polynomials of
degree at most `n`. Then there are `D_β < 0` and constants `G(M) ≥ 0` such that
`∑_j |ℓ_j(x_b)| ≤ |x_b^{ρ_I}| (1 + ∑_α |y_α(b)|)^n e^{∑_β D_β t_β(b)} G(M)`
for every point `b` of the relative positive split component of `P_I ∩ M_Q` with root coordinates
`t_β(b) ≥ −M` and every `x_b ∈ A_I` with the image of `b` in `G(𝔸)`. -/
theorem exists_sum_norm_le_of_mem_splitOrbitSpace {k n m : ℕ}
    (lam : Fin k → ComplexCharacterParameter F (fam.P I))
    (dc : Fin k → characterLattice fam.T → ℝ) (hdc : ∀ l α, dc l α < 0)
    (hnorm : ∀ l, ∀ S : Finset (characterLattice fam.T),
      (S : Set (characterLattice fam.T)) = Q.val \ I.val →
      ∀ (x : AdelicGroupPoints F (fam.P I)) (t : AdelicGroupPoints F fam.T.toGrp)
        (v : V fam.T), v ∈ rootAnnihilator fam.T I.val →
        map F (fam.P I) G (fam.p I) x = map F fam.T.toGrp G fam.i t →
        characterLog F fam.T.toGrp t = cocharacterFunctional v →
        ‖parameterPower F (fam.P I) (lam l) x‖ =
          ‖fam.halfModulus I x‖ * Real.exp (∑ α ∈ S, dc l α * eval fam.T α v))
    (ℓ : Fin m → fam.positiveSplitComponent I → ℂ)
    (hℓ : ∀ j, ℓ j ∈ fam.splitOrbitSpace I lam n) :
    ∃ (Dv : (low).relativeSimpleRoots L → ℝ) (Gc : ℝ → ℝ), (∀ β, Dv β < 0) ∧
      (∀ M₀, 0 ≤ Gc M₀) ∧
      ∀ (M₀ : ℝ) (b : relativePositiveSubgroup ((low).l L ≫ (low).p L) ((low).a L))
        (xb : fam.positiveSplitComponent I) (t : intrinsicSubgroup F fam.T),
        map F (fam.P I) G (fam.p I) xb.val = map F fam.T.toGrp G fam.i t.val →
        characterLog F fam.T.toGrp t.val = cocharacterFunctional
          ((low).relativeSplitVector L ((low).relativeSplitCoordinatesEquiv L b)) →
        (∀ β, -M₀ ≤ (low).relativeSplitRootCoordinates L
          ((low).relativeSplitCoordinatesEquiv L b) β) →
        ∑ j, ‖ℓ j xb‖ ≤ ‖fam.halfModulus I xb.val‖ *
          (1 + ∑ α, |(low).relativeSplitCoordinatesEquiv L b α|) ^ n *
          Real.exp (∑ β, Dv β * (low).relativeSplitRootCoordinates L
            ((low).relativeSplitCoordinatesEquiv L b) β) * Gc M₀ := by
  classical
  choose P hP hPe using fun j => fam.exists_eq_sum_splitOrbitMap_of_mem I (hℓ j)
  -- growth of the polynomials along relative split vectors
  let A : ((low).relativeSimpleRoots L → ℝ) →ₗ[ℝ] RealCharacterDual F (fam.P I) :=
    (fam.splitDual I).comp ((low).relativeSplitVector L)
  choose Bg hBg0 hBg using fun j l =>
    exists_norm_le_of_mem_polynomialFunctions (polynomialFunctions_comp_linear A (hP j l))
  -- the relative simple roots of the Levi
  have hroots := (fam.intrinsicStandardRootData Q).2.2.1
  let S : Finset (characterLattice fam.T) := (low).relativeSimpleRoots L
  have hSeq : (S : Set (characterLattice fam.T)) = Q.val \ I.val := by
    ext β
    exact ((low).mem_relativeSimpleRoots_iff L β).trans
      (and_congr (Set.ext_iff.mp hroots β) Iff.rfl)
  -- the exponents
  choose Dv hDv hDle using fun β : (low).relativeSimpleRoots L =>
    exists_neg_forall_le (fun l : Fin k => dc l β.val) (fun l => hdc l β.val)
  refine ⟨Dv, fun M₀ => ∑ j, ∑ l, Bg j l * Real.exp (∑ β, (Dv β - dc l β.val) * M₀), hDv,
    fun M₀ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ =>
      mul_nonneg (hBg0 j l) (Real.exp_pos _).le, ?_⟩
  intro M₀ b xb t hxt htlog hch
  set y := (low).relativeSplitCoordinatesEquiv L b with hy
  have hmem : (low).relativeSplitVector L y ∈ rootAnnihilator fam.T I.val :=
    (mem_rootAnnihilator _ _).mpr fun β hβ => (low).eval_relativeSplitVector L hβ _
  have hlog : characterLog F (fam.P I) xb.val = A y :=
    fam.characterLog_eq_splitDual_of_torusPoint I xb.val t.val _ htlog hxt
  refine sum_le_of_chamber_orbit M₀ hch (fun l β => dc l β.val) Dv (fun l β => hDle β l) Bg hBg0
    ‖fam.halfModulus I xb.val‖ ((1 + ∑ α, |y α|) ^ n) (norm_nonneg _)
    (pow_nonneg (by
      linarith [Finset.sum_nonneg fun (α : (low).relativeSimpleRoots L)
        (_ : α ∈ Finset.univ) => abs_nonneg (y α)]) _)
    (fun j => ‖ℓ j xb‖) (fun j => ?_)
  rw [hPe j, Finset.sum_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  have hexp : ∑ α ∈ S, dc l α * eval fam.T α ((low).relativeSplitVector L y) =
      ∑ β, dc l β.val * (low).relativeSplitRootCoordinates L y β :=
    (Finset.sum_coe_sort ((low).relativeSimpleRoots L)
      (fun α => dc l α * eval fam.T α ((low).relativeSplitVector L y))).symm
  change ‖parameterPower F (fam.P I) (lam l) xb.val *
    P j l (characterLog F (fam.P I) xb.val)‖ ≤ _
  rw [norm_mul, hnorm l S hSeq xb.val t.val _ hmem hxt htlog, hexp, hlog]
  exact mul_le_mul_of_nonneg_left (hBg j l y)
    (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)

end StandardParabolicFamily

end Langlands.Global

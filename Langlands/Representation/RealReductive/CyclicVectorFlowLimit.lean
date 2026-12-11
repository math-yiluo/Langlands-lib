import Langlands.Representation.RealReductive.IwasawaOppositeCell

/-!
# Limits of compact extensions along the flow `b_t k b_t⁻¹`

Let `χ` be a continuous covariant function on `K` and `F = compactExtension σ λ χ` its extension
to `G`. For `H_μ` in the open chamber, trace dual to `μ = -Re λ - ρ`, this module computes the
limit of `F(b_m k b_m⁻¹)`, `b_m = exp(m H_μ)`, `m → ∞` in `ℕ`, for every `k ∈ K`: it is
`π_λ(s)⁻¹ χ(1)` when `k = n s` lies in the opposite cell `N̄ S`, and `0` otherwise. The values
stay bounded by `sup ‖χ‖`.
-/

set_option autoImplicit false

noncomputable section

open Topology Filter

namespace Langlands.RealReductive

universe u v w

attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

namespace HilbertRepresentation

/-- A unitary representation acts by isometries. -/
theorem IsUnitary.norm_action {H : Type v} [Group H] [TopologicalSpace H]
    {σ : HilbertRepresentation.{v, w} H} (hσ : σ.IsUnitary) (h : H) (x : σ.Space) :
    ‖σ.action h x‖ = ‖x‖ := by
  have e := hσ h x x
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at e
  have e' : ‖σ.action h x‖ ^ 2 = ‖x‖ ^ 2 := by exact_mod_cast e
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp e'

end HilbertRepresentation

namespace ParabolicPair

variable {R : RealReductiveGroup 𝔸 G} {P : ParabolicPair R}
  {σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup}

/-- **The norm of a compact extension**: for unitary `σ`,
`‖F(g)‖ = exp(-Re λ(H(g)) - ρ(H(g))) ‖f(κ(g))‖`. -/
theorem norm_compactExtension (hσ : σ.IsUnitary) (lam : P.ComplexDual)
    (f : R.maximalCompact → σ.Space) (g : G) :
    ‖P.compactExtension σ lam f g‖ =
      Real.exp (-(lam (P.iwasawaHeight g)).re - P.rho (P.iwasawaHeight g)) *
        ‖f (P.compactPart g)‖ := by
  rw [compactExtension, inducingRep_apply, smul_apply, norm_smul,
    Complex.norm_exp, hσ.norm_action, map_inv, P.splitCoord_inv, map_neg, map_neg]
  congr 2

/-- Conjugation by `exp X ∈ A` does not change the inducing representation. -/
theorem inducingRep_conj_splitPartExp (lam : P.ComplexDual) (X : P.splitPart)
    (s : P.inducingSubgroup) :
    P.inducingRep σ lam (⟨P.splitPartExp X, P.leviSubgroup_le_inducingSubgroup
        (P.splitPartExp X).2⟩ * s * (⟨P.splitPartExp X, P.leviSubgroup_le_inducingSubgroup
        (P.splitPartExp X).2⟩)⁻¹) = P.inducingRep σ lam s := by
  have hz : P.inducingLevi (⟨P.splitPartExp X, P.leviSubgroup_le_inducingSubgroup
        (P.splitPartExp X).2⟩ * s * (⟨P.splitPartExp X, P.leviSubgroup_le_inducingSubgroup
        (P.splitPartExp X).2⟩)⁻¹) = P.inducingLevi s := by
    rw [map_mul, map_mul, map_inv, P.inducingLevi_of_mem_leviSubgroup (P.splitPartExp X).2]
    change P.splitPartExp X * P.inducingLevi s * (P.splitPartExp X)⁻¹ = P.inducingLevi s
    rw [← (P.commute_splitPartExp (P.inducingLevi s) X).eq, mul_inv_cancel_right]
  rw [inducingRep_apply, inducingRep_apply, hz]

/-- The flow of a product with an element of `S`. -/
theorem compactExtension_splitFlow_mul (lam : P.ComplexDual) {χ : R.maximalCompact → σ.Space}
    (hχ : P.IsCompactCovariant σ χ) (H : P.splitPart) (n : G) (s : P.inducingSubgroup) (t : ℝ) :
    P.compactExtension σ lam χ (P.splitFlow H (n * s) t) =
      P.inducingRep σ lam s⁻¹ (P.compactExtension σ lam χ (P.splitFlow H n t)) := by
  set bS : P.inducingSubgroup :=
    ⟨P.splitPartExp (t • H), P.leviSubgroup_le_inducingSubgroup (P.splitPartExp (t • H)).2⟩
  have e : P.splitFlow H (n * s) t = P.splitFlow H n t * ((bS * s * bS⁻¹ : P.inducingSubgroup) : G) := by
    simp only [splitFlow, bS, Subgroup.coe_mul, Subgroup.coe_inv]
    group
  rw [e, compactExtension_mul hχ, show (bS * s * bS⁻¹)⁻¹ = bS * s⁻¹ * bS⁻¹ by group,
    P.inducingRep_conj_splitPartExp]

/-! ## Bounds and limits along the flow -/

/-- **Boundedness along the flow**: if `μ = -Re λ - ρ` has trace dual `H_μ`, then
`‖F(b_t k b_t⁻¹)‖ ≤ C` for `k ∈ K`, `t ≥ 0` and every bound `C` of `‖χ‖`. -/
theorem norm_compactExtension_splitFlow_le (hP : P.IsMinimal) (hσ : σ.IsUnitary)
    {lam : P.ComplexDual} {μ : Module.Dual ℝ P.splitPart}
    (hlam : ∀ X, μ X = -(lam X).re - P.rho X) {Hμ : P.splitPart} (hμ : P.IsTraceDual μ Hμ)
    {χ : R.maximalCompact → σ.Space} {C : ℝ} (hC : ∀ k, ‖χ k‖ ≤ C)
    (k : R.maximalCompact) {t : ℝ} (ht : 0 ≤ t) :
    ‖P.compactExtension σ lam χ (P.splitFlow Hμ k t)‖ ≤ C := by
  rw [norm_compactExtension hσ, ← hlam]
  have h1 : Real.exp (μ (P.iwasawaHeight (P.splitFlow Hμ k t))) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (P.iwasawaHeight_splitFlow_compact_nonpos hP hμ k ht)
  calc _ ≤ 1 * C := mul_le_mul h1 (hC _) (norm_nonneg _) zero_le_one
    _ = C := one_mul C

/-- **Decay off the opposite cell**: for `k ∈ K \ N̄ S`, `F(b_m k b_m⁻¹) → 0`. -/
theorem tendsto_compactExtension_splitFlow_of_not_mem (hR : R.IsInnerType) (hP : P.IsMinimal)
    (hσ : σ.IsUnitary) {lam : P.ComplexDual} {μ : Module.Dual ℝ P.splitPart}
    (hlam : ∀ X, μ X = -(lam X).re - P.rho X) {Hμ : P.splitPart} (hμ : P.IsTraceDual μ Hμ)
    (hH : ∀ α ∈ P.positiveRoots, 0 < α Hμ)
    {χ : R.maximalCompact → σ.Space} {C : ℝ} (hC : ∀ k, ‖χ k‖ ≤ C)
    {k : R.maximalCompact} (hk : (k : G) ∉ P.oppositeCell) :
    Tendsto (fun m : ℕ => P.compactExtension σ lam χ (P.splitFlow Hμ k m)) atTop (𝓝 0) := by
  obtain ⟨δ₀, hδ₀, hle⟩ := P.exists_iwasawaHeight_splitFlow_le hR hP hμ hH
  have hb : ∀ m : ℕ, ‖P.compactExtension σ lam χ (P.splitFlow Hμ k m)‖ ≤
      C * Real.exp (-(δ₀ / 2)) ^ m := fun m => by
    rw [norm_compactExtension hσ, ← hlam, ← Real.exp_nat_mul, mul_comm C]
    refine mul_le_mul (Real.exp_le_exp.mpr ?_) (hC _) (norm_nonneg _) (Real.exp_pos _).le
    have := hle k hk m (Nat.cast_nonneg m)
    linarith
  refine squeeze_zero_norm hb ?_
  have h : Tendsto (fun m : ℕ => Real.exp (-(δ₀ / 2)) ^ m) atTop (𝓝 0) := by
    refine tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le ?_
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  simpa using h.const_mul C

/-- **The limit on the opposite cell**: for `n ∈ N̄` and `s ∈ S`,
`F(b_m n s b_m⁻¹) → π_λ(s)⁻¹ χ(1)`. -/
theorem tendsto_compactExtension_splitFlow_of_mem {lam : P.ComplexDual}
    {χ : R.maximalCompact → σ.Space} (hχ : P.IsCompactCovariant σ χ) (hχc : Continuous χ)
    {H : P.splitPart} (hH : ∀ α ∈ P.positiveRoots, 0 < α H) {n : G}
    (hn : n ∈ P.oppositePair.nilradicalSubgroup) (s : P.inducingSubgroup) :
    Tendsto (fun m : ℕ => P.compactExtension σ lam χ (P.splitFlow H (n * s) m)) atTop
      (𝓝 (P.inducingRep σ lam s⁻¹ (χ 1))) := by
  simp_rw [P.compactExtension_splitFlow_mul lam hχ]
  have h := ((continuous_compactExtension (ν := lam) hχ hχc).tendsto 1).comp
    (P.tendsto_splitFlow_of_mem_oppositeNilradicalSubgroup hH hn)
  have h1 : P.compactExtension σ lam χ 1 = χ 1 := by
    simpa using compactExtension_apply_compact (ν := lam) hχ 1
  rw [h1] at h
  exact ((P.inducingRep σ lam s⁻¹).continuous.tendsto _).comp h

open Classical in
variable (σ) in
/-- **The opposite-cell limit function**: `π_λ(s)⁻¹ w` at `g = n s ∈ N̄ S`, for a chosen such
factorization, and `0` off the opposite cell. -/
def oppositeLimit (lam : P.ComplexDual) (w : σ.Space) (g : G) : σ.Space :=
  if h : g ∈ P.oppositeCell then
    P.inducingRep σ lam
      (⟨h.choose_spec.2.choose, h.choose_spec.2.choose_spec.1⟩ : P.inducingSubgroup)⁻¹ w
  else 0

/-- **The limit along the flow**: for every `k ∈ K`, `F(b_m k b_m⁻¹)` tends to the opposite-cell
limit function of `χ(1)` at `k`. -/
theorem tendsto_compactExtension_splitFlow (hR : R.IsInnerType) (hP : P.IsMinimal)
    (hσ : σ.IsUnitary) {lam : P.ComplexDual} {μ : Module.Dual ℝ P.splitPart}
    (hlam : ∀ X, μ X = -(lam X).re - P.rho X) {Hμ : P.splitPart} (hμ : P.IsTraceDual μ Hμ)
    (hH : ∀ α ∈ P.positiveRoots, 0 < α Hμ)
    {χ : R.maximalCompact → σ.Space} (hχ : P.IsCompactCovariant σ χ) (hχc : Continuous χ)
    {C : ℝ} (hC : ∀ k, ‖χ k‖ ≤ C) (k : R.maximalCompact) :
    Tendsto (fun m : ℕ => P.compactExtension σ lam χ (P.splitFlow Hμ k m)) atTop
      (𝓝 (P.oppositeLimit σ lam (χ 1) k)) := by
  by_cases hk : (k : G) ∈ P.oppositeCell
  · simp only [oppositeLimit, hk, ↓reduceDIte]
    have h := P.tendsto_compactExtension_splitFlow_of_mem (lam := lam) hχ hχc hH
      hk.choose_spec.1 ⟨_, hk.choose_spec.2.choose_spec.1⟩
    refine h.congr fun m => ?_
    exact congrArg (fun g => P.compactExtension σ lam χ (P.splitFlow Hμ g m))
      hk.choose_spec.2.choose_spec.2
  · simp only [oppositeLimit, hk, ↓reduceDIte]
    exact P.tendsto_compactExtension_splitFlow_of_not_mem hR hP hσ hlam hμ hH hC hk

/-- The opposite-cell limit function is bounded by every bound of `‖χ‖` on `K`. -/
theorem norm_oppositeLimit_le (hR : R.IsInnerType) (hP : P.IsMinimal)
    (hσ : σ.IsUnitary) {lam : P.ComplexDual} {μ : Module.Dual ℝ P.splitPart}
    (hlam : ∀ X, μ X = -(lam X).re - P.rho X) {Hμ : P.splitPart} (hμ : P.IsTraceDual μ Hμ)
    (hH : ∀ α ∈ P.positiveRoots, 0 < α Hμ)
    {χ : R.maximalCompact → σ.Space} (hχ : P.IsCompactCovariant σ χ) (hχc : Continuous χ)
    {C : ℝ} (hC : ∀ k, ‖χ k‖ ≤ C) (k : R.maximalCompact) :
    ‖P.oppositeLimit σ lam (χ 1) k‖ ≤ C :=
  le_of_tendsto (P.tendsto_compactExtension_splitFlow hR hP hσ hlam hμ hH hχ hχc hC k).norm
    (Eventually.of_forall fun m =>
      P.norm_compactExtension_splitFlow_le hP hσ hlam hμ hC k (Nat.cast_nonneg m))

/-- `Z_G(A)` commutes with the flow: `b (g m) b⁻¹ = (b g b⁻¹) m` for `m ∈ Z_G(A)`. -/
theorem splitFlow_mul_of_mem_leviSubgroup (H : P.splitPart) (g : G) {z : G}
    (hz : z ∈ P.leviSubgroup) (t : ℝ) :
    P.splitFlow H (g * z) t = P.splitFlow H g t * z := by
  have hc : z * (P.splitPartExp (t • H) : G) = (P.splitPartExp (t • H) : G) * z :=
    congrArg Subtype.val (P.commute_splitPartExp ⟨z, hz⟩ (t • H)).eq
  have hc' : (P.splitPartExp (t • H) : G) * z * (P.splitPartExp (t • H) : G)⁻¹ = z := by
    rw [← hc, mul_inv_cancel_right]
  simp only [splitFlow]
  calc (P.splitPartExp (t • H) : G) * (g * z) * (P.splitPartExp (t • H) : G)⁻¹
      = (P.splitPartExp (t • H) : G) * g * (P.splitPartExp (t • H) : G)⁻¹ *
          ((P.splitPartExp (t • H) : G) * z * (P.splitPartExp (t • H) : G)⁻¹) := by group
    _ = _ := by rw [hc']

/-- **Covariance of the limit**: `k ↦ (opposite-cell limit of χ(1))(k)` satisfies the covariance
of the compact picture. -/
theorem isCompactCovariant_oppositeLimit (hR : R.IsInnerType) (hP : P.IsMinimal)
    (hσ : σ.IsUnitary) {lam : P.ComplexDual} {μ : Module.Dual ℝ P.splitPart}
    (hlam : ∀ X, μ X = -(lam X).re - P.rho X) {Hμ : P.splitPart} (hμ : P.IsTraceDual μ Hμ)
    (hH : ∀ α ∈ P.positiveRoots, 0 < α Hμ)
    {χ : R.maximalCompact → σ.Space} (hχ : P.IsCompactCovariant σ χ) (hχc : Continuous χ)
    {C : ℝ} (hC : ∀ k, ‖χ k‖ ≤ C) :
    P.IsCompactCovariant σ (fun k : R.maximalCompact => P.oppositeLimit σ lam (χ 1) k) := by
  intro k m hmK hmM
  have h1 := P.tendsto_compactExtension_splitFlow hR hP hσ hlam hμ hH hχ hχc hC (k * ⟨m, hmK⟩)
  have h2 := ((σ.action ⟨m, hmM⟩⁻¹).continuous.tendsto _).comp
    (P.tendsto_compactExtension_splitFlow hR hP hσ hlam hμ hH hχ hχc hC k)
  refine tendsto_nhds_unique h1 (h2.congr fun j => ?_)
  have hmS : m ∈ P.inducingSubgroup := P.leviSubgroup_le_inducingSubgroup hmM.1
  have e : ((k * ⟨m, hmK⟩ : R.maximalCompact) : G) = (k : G) * m := rfl
  have hrep : P.inducingRep σ lam (⟨m, hmS⟩ : P.inducingSubgroup)⁻¹ = σ.action ⟨m, hmM⟩⁻¹ := by
    rw [P.inducingRep_of_mem σ lam (show ((⟨m, hmS⟩ : P.inducingSubgroup)⁻¹ : G) ∈
      P.zeroLeviSubgroup from P.zeroLeviSubgroup.inv_mem hmM)]
    rfl
  simp only [Function.comp_apply]
  rw [e, P.splitFlow_mul_of_mem_leviSubgroup Hμ _ hmM.1,
    show P.splitFlow Hμ (k : G) (j : ℝ) * m =
      P.splitFlow Hμ (k : G) (j : ℝ) * ((⟨m, hmS⟩ : P.inducingSubgroup) : G) from rfl,
    compactExtension_mul hχ, hrep]

end ParabolicPair

end Langlands.RealReductive

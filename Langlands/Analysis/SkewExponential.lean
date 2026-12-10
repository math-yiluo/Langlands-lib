import Langlands.Analysis.OperatorExponential
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Unitary exponentials of a skew family of operators with factorial growth

A `SkewSeries L V H` is a family `op : L →ₗ[ℝ] Module.End ℂ V` of complex-linear operators on a
complex vector space `V`, indexed by a real normed space `L` carrying a bilinear bracket `br`
with `op (br X Y) = op X op Y - op Y op X`, together with a dense complex-linear map
`ι : V → H` into a complex Hilbert space such that every `op X` is skew for the pulled-back
inner product and words in the operators satisfy a uniform factorial bound with constant `R`.

For `R ‖Z‖ < 1` the exponential series `ser Z v = ∑ₙ (n!)⁻¹ ι (op Z ^ n v)` converges in `H`,
is complex-linear in `v` and preserves the norm pulled back by `ι`: `‖ser Z v‖ = ‖ι v‖`
(`norm_ser`; `ι` need not be injective). It therefore induces a linear isometry of `ι(V)`, which
extends by density to a linear isometry `U Z` of `H` with `U Z (ι v) = ser Z v`. Along a line the
operators form a local one-parameter group (`U_smul_comp`), so `U Z` is unitary, and
`t ↦ U (t • Z) (ι v)` has derivative `ι (op Z v)` at `0`.
-/

noncomputable section

set_option autoImplicit false

open scoped InnerProductSpace Nat
open Filter Topology

namespace Langlands.Analysis

namespace OperatorExp

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
  {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The real-linear operators underlying a family of complex-linear operators. -/
def realOp (op : L →ₗ[ℝ] Module.End ℂ V) : L →ₗ[ℝ] Module.End ℝ V where
  toFun Z := (op Z).restrictScalars ℝ
  map_add' X Y := by ext v; simp
  map_smul' c X := by ext v; simp

@[simp]
theorem realOp_apply (op : L →ₗ[ℝ] Module.End ℂ V) (Z : L) (v : V) :
    realOp op Z v = op Z v := rfl

theorem realOp_pow_apply (op : L →ₗ[ℝ] Module.End ℂ V) (Z : L) (n : ℕ) (v : V) :
    (realOp op Z ^ n) v = (op Z ^ n) v := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih]
    rfl

theorem word_realOp_apply (op : L →ₗ[ℝ] Module.End ℂ V) {n : ℕ} (Z : Fin n → L) (v : V) :
    word (realOp op) Z v = (List.ofFn fun i => op (Z i)).prod v := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    simp only [word, List.ofFn_succ, List.prod_cons, Module.End.mul_apply] at ih ⊢
    rw [ih (fun i => Z i.succ)]
    rfl

/-- `psi θ Δ = Δ` when `θ Δ = 0`. -/
theorem psi_eq_self [CompleteSpace L] {θ : L →L[ℝ] L} {Δ : L} (h : θ Δ = 0) :
    psi θ Δ = Δ := by
  unfold psi
  rw [tsum_eq_single 0]
  · simp
  · intro m hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    show ((k.succ + 1)! : ℝ)⁻¹ • (θ ^ k) (θ Δ) = 0
    rw [h, map_zero, smul_zero]

/-- A skew family of operators with a uniform factorial bound (see the module docstring). -/
structure SkewSeries (L V H : Type*) [NormedAddCommGroup L] [NormedSpace ℝ L] [AddCommGroup V]
    [Module ℂ V] [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  /-- The dense map into the Hilbert space. -/
  ι : V →ₗ[ℂ] H
  /-- The operators. -/
  op : L →ₗ[ℝ] Module.End ℂ V
  /-- The bracket of `L`. -/
  br : L →ₗ[ℝ] L →ₗ[ℝ] L
  /-- The growth constant. -/
  R : ℝ
  R_pos : 0 < R
  bound : FactorialBound (ι.restrictScalars ℝ) (realOp op) R
  denseRange : DenseRange ι
  skew : ∀ (X : L) (u u' : V), ⟪ι (op X u), ι u'⟫_ℂ = -⟪ι u, ι (op X u')⟫_ℂ
  op_br : ∀ X Y : L, op (br X Y) = op X * op Y - op Y * op X
  br_self : ∀ X : L, br X X = 0

namespace SkewSeries

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (S : SkewSeries L V H)

/-- The exponential series `∑ₙ (n!)⁻¹ ι (op Z ^ n v)`. -/
def ser (Z : L) (v : V) : H :=
  opExp (S.ι.restrictScalars ℝ) (realOp S.op) Z v

theorem ι_pow (Z : L) (n : ℕ) (v : V) :
    (S.ι.restrictScalars ℝ) ((realOp S.op Z ^ n) v) = S.ι ((S.op Z ^ n) v) := by
  rw [realOp_pow_apply]
  rfl

/-- Two continuous maps that agree on `ι V` agree. -/
theorem ext_ι {f g : H → H} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ v, f (S.ι v) = g (S.ι v)) (x : H) : f x = g x :=
  S.denseRange.induction_on x (isClosed_eq hf hg) h

theorem realOp_br (X Y : L) :
    realOp S.op (S.br X Y) = realOp S.op X * realOp S.op Y - realOp S.op Y * realOp S.op X := by
  ext v
  simp [S.op_br]

variable [CompleteSpace H]

theorem hasSum_ser {Z : L} (hZ : S.R * ‖Z‖ < 1) (v : V) :
    HasSum (fun n : ℕ => ((n ! : ℝ)⁻¹) • S.ι ((S.op Z ^ n) v)) (S.ser Z v) := by
  have h := hasSum_opExp S.R_pos.le S.bound v hZ
  simp only [ι_pow] at h
  exact h

theorem ser_zero (v : V) : S.ser 0 v = S.ι v := by
  have h := S.hasSum_ser (Z := 0) (by simp) v
  have h2 := hasSum_single (f := fun n : ℕ => ((n ! : ℝ)⁻¹) • S.ι ((S.op 0 ^ n) v)) 0
    (fun n hn => by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      simp [pow_succ])
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, Module.End.one_apply,
    one_smul] at h2
  exact h.unique h2

theorem ser_add {Z : L} (hZ : S.R * ‖Z‖ < 1) (u v : V) :
    S.ser Z (u + v) = S.ser Z u + S.ser Z v := by
  refine (S.hasSum_ser hZ (u + v)).unique ?_
  convert (S.hasSum_ser hZ u).add (S.hasSum_ser hZ v) using 1
  funext n
  rw [map_add, map_add, smul_add]

theorem ser_smul {Z : L} (hZ : S.R * ‖Z‖ < 1) (c : ℂ) (v : V) :
    S.ser Z (c • v) = c • S.ser Z v := by
  refine (S.hasSum_ser hZ (c • v)).unique ?_
  convert (S.hasSum_ser hZ v).const_smul c using 1
  funext n
  rw [map_smul, map_smul, smul_comm]

/-- The exponential series as a complex-linear map. -/
def serLin {Z : L} (hZ : S.R * ‖Z‖ < 1) : V →ₗ[ℂ] H where
  toFun := S.ser Z
  map_add' := S.ser_add hZ
  map_smul' := S.ser_smul hZ

theorem serLin_apply {Z : L} (hZ : S.R * ‖Z‖ < 1) (v : V) : S.serLin hZ v = S.ser Z v := rfl

/-- The exponential series is isometric. -/
theorem norm_ser {Z : L} (hZ : S.R * ‖Z‖ < 1) (v : V) : ‖S.ser Z v‖ = ‖S.ι v‖ := by
  let _ : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
  have hskew : ∀ (X : L) (u u' : V),
      ⟪(S.ι.restrictScalars ℝ) (realOp S.op X u), (S.ι.restrictScalars ℝ) u'⟫_ℝ =
        -⟪(S.ι.restrictScalars ℝ) u, (S.ι.restrictScalars ℝ) (realOp S.op X u')⟫_ℝ := by
    intro X u u'
    change RCLike.re ⟪S.ι (S.op X u), S.ι u'⟫_ℂ = -RCLike.re ⟪S.ι u, S.ι (S.op X u')⟫_ℂ
    rw [S.skew, map_neg]
  have h := inner_opExp_opExp S.R_pos.le S.bound hskew hZ v v
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

/-- The isometry `exp(Z)` of `H`, for `R ‖Z‖ < 1` (and the identity otherwise). -/
def U (Z : L) : H →ₗᵢ[ℂ] H := by
  classical
  exact if hZ : S.R * ‖Z‖ < 1 then
    (S.serLin hZ).extendOfIsometry S.denseRange (S.norm_ser hZ) else LinearIsometry.id

theorem U_ι {Z : L} (hZ : S.R * ‖Z‖ < 1) (v : V) : S.U Z (S.ι v) = S.ser Z v := by
  simp only [U, hZ, ↓reduceDIte]
  exact LinearMap.extendOfIsometry_eq _ _ _ v

theorem inner_U (Z : L) (x y : H) : ⟪S.U Z x, S.U Z y⟫_ℂ = ⟪x, y⟫_ℂ :=
  (S.U Z).inner_map_map x y

theorem U_zero_apply (x : H) : S.U 0 x = x :=
  S.ext_ι (S.U 0).continuous continuous_id
    (fun v => by rw [U_ι _ (by simp), ser_zero]; rfl) x

/-! ### Derivatives along lines and the one-parameter law -/

section Line

variable [FiniteDimensional ℝ L]

/-- The derivative of the exponential series along a line through `0`. -/
theorem hasDerivAt_ser_smul (Z : L) (v : V) {t : ℝ} (ht : S.R * ‖t • Z‖ < 1) :
    HasDerivAt (fun s : ℝ => S.ser (s • Z) v) (S.ser (t • Z) (S.op Z v)) t := by
  have hμ : HasDerivAt (fun s : ℝ => s • Z) Z t := by
    simpa using (hasDerivAt_id t).smul_const Z
  let θ : L →L[ℝ] L := LinearMap.toContinuousLinearMap (S.br.flip (t • Z))
  have hθ : ∀ X, realOp S.op (θ X) =
      realOp S.op X * realOp S.op (t • Z) - realOp S.op (t • Z) * realOp S.op X := by
    intro X
    rw [← realOp_br]
    rfl
  have h := hasDerivAt_opExp_comp S.R_pos S.bound v hμ ht θ hθ
  have hθZ : θ Z = 0 := by
    change S.br Z (t • Z) = 0
    rw [map_smul, S.br_self, smul_zero]
  rw [psi_eq_self hθZ] at h
  exact h

omit [CompleteSpace H] [FiniteDimensional ℝ L] in
theorem norm_smul_lt {Z : L} {s t : ℝ} (h : S.R * ‖Z‖ * t < 1) (hs : |s| ≤ t) :
    S.R * ‖s • Z‖ < 1 := by
  rw [norm_smul, Real.norm_eq_abs]
  calc S.R * (|s| * ‖Z‖) ≤ S.R * ‖Z‖ * t := by
        nlinarith [mul_nonneg (mul_nonneg S.R_pos.le (norm_nonneg Z)) (sub_nonneg.2 hs)]
    _ < 1 := h

/-- **One-parameter law on `ι V`**, for `0 ≤ t`. -/
theorem U_ser_smul (Z : L) (v : V) {s t : ℝ} (ht : 0 ≤ t)
    (h : S.R * ‖Z‖ * (|s| + t) < 1) :
    S.U (s • Z) (S.ser (t • Z) v) = S.ser ((s + t) • Z) v := by
  have hball : ∀ σ : ℝ, |σ| ≤ |s| + t → S.R * ‖σ • Z‖ < 1 := fun σ hσ => S.norm_smul_lt h hσ
  have hs : S.R * ‖s • Z‖ < 1 := hball s (by linarith)
  let D : ℝ → V → H := fun τ u => S.U (s • Z) (S.ser (τ • Z) u) - S.ser ((s + τ) • Z) u
  have hτ : ∀ τ ∈ Set.Icc (0 : ℝ) t, |τ| ≤ |s| + t ∧ |s + τ| ≤ |s| + t := by
    intro τ hτ
    have h1 : |τ| = τ := abs_of_nonneg hτ.1
    refine ⟨by rw [h1]; linarith [abs_nonneg s, hτ.2], ?_⟩
    calc |s + τ| ≤ |s| + |τ| := abs_add_le _ _
      _ ≤ |s| + t := by rw [h1]; linarith [hτ.2]
  have hD : ∀ τ ∈ Set.Icc (0 : ℝ) t, ∀ u,
      HasDerivAt (fun τ => D τ u) (D τ (realOp S.op Z u)) τ := by
    intro τ hτ' u
    obtain ⟨h1, h2⟩ := hτ τ hτ'
    have e1 : HasDerivAt (fun τ => S.U (s • Z) (S.ser (τ • Z) u))
        (S.U (s • Z) (S.ser (τ • Z) (S.op Z u))) τ := by
      have h0 := S.hasDerivAt_ser_smul Z u (hball τ h1)
      exact (((S.U (s • Z)).toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt
        (x := S.ser (τ • Z) u)).comp_hasDerivAt τ h0
    have e2 := HasDerivAt.comp_const_add s τ (S.hasDerivAt_ser_smul Z u (hball (s + τ) h2))
    exact e1.sub e2
  have hD0 : ∀ u, D 0 u = 0 := by
    intro u
    simp only [D, zero_smul, add_zero, ser_zero, U_ι _ hs, sub_self]
  have hM : ∀ τ ∈ Set.Icc (0 : ℝ) t, ∀ u, ‖D τ u‖ ≤ 2 * ‖(S.ι.restrictScalars ℝ) u‖ := by
    intro τ hτ' u
    obtain ⟨h1, h2⟩ := hτ τ hτ'
    calc ‖D τ u‖ ≤ ‖S.U (s • Z) (S.ser (τ • Z) u)‖ + ‖S.ser ((s + τ) • Z) u‖ := norm_sub_le _ _
      _ = 2 * ‖(S.ι.restrictScalars ℝ) u‖ := by
        rw [LinearIsometry.norm_map, S.norm_ser (hball τ h1), S.norm_ser (hball (s + τ) h2)]
        simp only [LinearMap.coe_restrictScalars]
        ring
  have hRt : S.R * ‖Z‖ * t < 1 := by
    nlinarith [mul_nonneg (mul_nonneg S.R_pos.le (norm_nonneg Z)) (abs_nonneg s)]
  have := eq_zero_of_hasDerivAt_op S.R_pos.le S.bound D hD hD0 (by norm_num) hM v ht hRt
  exact sub_eq_zero.mp this

/-- **One-parameter law**: `U (s • Z) ∘ U (t • Z) = U ((s + t) • Z)` when
`R ‖Z‖ (|s| + |t|) < 1`. -/
theorem U_smul_comp (Z : L) {s t : ℝ} (h : S.R * ‖Z‖ * (|s| + |t|) < 1) (x : H) :
    S.U (s • Z) (S.U (t • Z) x) = S.U ((s + t) • Z) x := by
  refine S.ext_ι ((S.U (s • Z)).continuous.comp (S.U (t • Z)).continuous)
    (S.U ((s + t) • Z)).continuous (fun v => ?_) x
  have ht : S.R * ‖t • Z‖ < 1 := S.norm_smul_lt h (by linarith [abs_nonneg s])
  have hst : S.R * ‖(s + t) • Z‖ < 1 := S.norm_smul_lt h (abs_add_le s t)
  rw [Function.comp_apply, U_ι _ ht, U_ι _ hst]
  rcases le_or_gt 0 t with h0 | h0
  · exact S.U_ser_smul Z v h0 (by rwa [abs_of_nonneg h0] at h)
  · have h' : S.R * ‖-Z‖ * (|-s| + -t) < 1 := by
      rwa [norm_neg, abs_neg, ← abs_of_neg h0]
    have := S.U_ser_smul (-Z) v (by linarith) h'
    rwa [neg_smul_neg, neg_smul_neg, show -s + -t = -(s + t) by ring, neg_smul_neg] at this

/-- `U (-Z)` inverts `U Z` when `2 R ‖Z‖ < 1`. -/
theorem U_neg_U {Z : L} (hZ : 2 * (S.R * ‖Z‖) < 1) (x : H) : S.U (-Z) (S.U Z x) = x := by
  have h : S.R * ‖Z‖ * (|(-1 : ℝ)| + |(1 : ℝ)|) < 1 := by norm_num; linarith
  have := S.U_smul_comp Z h x
  rwa [neg_one_smul, one_smul, show (-1 + 1 : ℝ) = 0 by norm_num, zero_smul,
    U_zero_apply] at this

/-- The derivative of `s ↦ U (s • Z) (ι v)` at `t` is `U (t • Z) (ι (op Z v))`, for
`R ‖t Z‖ < 1`. -/
theorem hasDerivAt_U_smul (Z : L) (v : V) {t : ℝ} (ht : S.R * ‖t • Z‖ < 1) :
    HasDerivAt (fun s : ℝ => S.U (s • Z) (S.ι v)) (S.U (t • Z) (S.ι (S.op Z v))) t := by
  have h := S.hasDerivAt_ser_smul Z v ht
  rw [← S.U_ι ht] at h
  refine h.congr_of_eventuallyEq ?_
  have hc : ContinuousAt (fun s : ℝ => S.R * ‖s • Z‖) t :=
    continuousAt_const.mul ((continuous_id.smul continuous_const).norm.continuousAt)
  filter_upwards [hc.eventually_lt continuousAt_const ht] with s hs
  exact S.U_ι hs v

/-- The derivative of `t ↦ U (t • Z) (ι v)` at `0` is `ι (op Z v)`. -/
theorem hasDerivAt_U_smul_zero (Z : L) (v : V) :
    HasDerivAt (fun t : ℝ => S.U (t • Z) (S.ι v)) (S.ι (S.op Z v)) 0 := by
  have h := S.hasDerivAt_U_smul Z v (t := 0) (by simp)
  rwa [zero_smul, U_zero_apply] at h

/-- The derivative of `s ↦ U (μ s) (ι v)` along a differentiable curve `μ` with
`R ‖μ t‖ < 1`, when `psi (br(·, μ t)) (μ' t) = Y`: it is `U (μ t) (ι (op Y v))`. -/
theorem hasDerivAt_U_curve {μ : ℝ → L} {μ' Y : L} {t : ℝ} (hμ : HasDerivAt μ μ' t)
    (hR : S.R * ‖μ t‖ < 1)
    (hψ : psi (LinearMap.toContinuousLinearMap (S.br.flip (μ t))) μ' = Y) (v : V) :
    HasDerivAt (fun s => S.U (μ s) (S.ι v)) (S.U (μ t) (S.ι (S.op Y v))) t := by
  let θ : L →L[ℝ] L := LinearMap.toContinuousLinearMap (S.br.flip (μ t))
  have hθ : ∀ X, realOp S.op (θ X) =
      realOp S.op X * realOp S.op (μ t) - realOp S.op (μ t) * realOp S.op X := by
    intro X
    rw [← realOp_br]
    rfl
  have h := hasDerivAt_opExp_comp S.R_pos S.bound v hμ hR θ hθ
  rw [hψ] at h
  change HasDerivAt (fun s => S.ser (μ s) v) (S.ser (μ t) (S.op Y v)) t at h
  rw [← S.U_ι hR] at h
  refine h.congr_of_eventuallyEq ?_
  have hc : ContinuousAt (fun s : ℝ => S.R * ‖μ s‖) t :=
    continuousAt_const.mul hμ.continuousAt.norm
  filter_upwards [hc.eventually_lt continuousAt_const hR] with s hs
  exact S.U_ι hs v

/-- **Composition along a curve.** Let `μ` be a differentiable curve with `μ 0 = X`,
`R ‖μ s‖ < 1` and `psi (br(·, μ s)) (μ' s) = Y` for `s ∈ [0, T]`. Then
`U X ∘ U (T • Y) = U (μ T)` when `R ‖Y‖ T < 1`. -/
theorem U_comp_of_curve {X Y : L} {μ μ' : ℝ → L} {T : ℝ} (hT : 0 ≤ T)
    (hRY : S.R * ‖Y‖ * T < 1) (hμ : ∀ s ∈ Set.Icc 0 T, HasDerivAt μ (μ' s) s)
    (hμ0 : μ 0 = X) (hμR : ∀ s ∈ Set.Icc 0 T, S.R * ‖μ s‖ < 1)
    (hψ : ∀ s ∈ Set.Icc 0 T, psi (LinearMap.toContinuousLinearMap (S.br.flip (μ s))) (μ' s) = Y)
    (x : H) : S.U X (S.U (T • Y) x) = S.U (μ T) x := by
  refine S.ext_ι ((S.U X).continuous.comp (S.U (T • Y)).continuous) (S.U (μ T)).continuous
    (fun w => ?_) x
  have hsY : ∀ s ∈ Set.Icc 0 T, S.R * ‖s • Y‖ < 1 := fun s hs =>
    S.norm_smul_lt hRY (by rw [abs_of_nonneg hs.1]; exact hs.2)
  let D : ℝ → V → H := fun s u => S.U X (S.U (s • Y) (S.ι u)) - S.U (μ s) (S.ι u)
  have hD : ∀ s ∈ Set.Icc 0 T, ∀ u,
      HasDerivAt (fun s => D s u) (D s (realOp S.op Y u)) s := by
    intro s hs u
    have h1 := S.hasDerivAt_U_smul Y u (hsY s hs)
    have e1 : HasDerivAt (fun s => S.U X (S.U (s • Y) (S.ι u)))
        (S.U X (S.U (s • Y) (S.ι (S.op Y u)))) s := by
      exact (((S.U X).toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt
        (x := S.U (s • Y) (S.ι u))).comp_hasDerivAt s h1
    exact e1.sub (S.hasDerivAt_U_curve (hμ s hs) (hμR s hs) (hψ s hs) u)
  have hD0 : ∀ u, D 0 u = 0 := by
    intro u
    simp only [D, zero_smul, U_zero_apply, hμ0, sub_self]
  have hM : ∀ s ∈ Set.Icc 0 T, ∀ u, ‖D s u‖ ≤ 2 * ‖(S.ι.restrictScalars ℝ) u‖ := by
    intro s _ u
    calc ‖D s u‖ ≤ ‖S.U X (S.U (s • Y) (S.ι u))‖ + ‖S.U (μ s) (S.ι u)‖ := norm_sub_le _ _
      _ = 2 * ‖(S.ι.restrictScalars ℝ) u‖ := by
        rw [LinearIsometry.norm_map, LinearIsometry.norm_map, LinearIsometry.norm_map]
        simp only [LinearMap.coe_restrictScalars]
        ring
  have := eq_zero_of_hasDerivAt_op S.R_pos.le S.bound D hD hD0 (by norm_num) hM w hT hRY
  exact sub_eq_zero.mp this

end Line

end SkewSeries

end OperatorExp

end Langlands.Analysis

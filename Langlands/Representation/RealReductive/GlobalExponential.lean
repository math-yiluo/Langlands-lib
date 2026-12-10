import Langlands.Representation.RealReductive.LocalGroupLaw

/-!
# The isometries `exp X` of a skew series for all `X`

Let `S` be a skew series on a finite-dimensional real normed space `L` with values in a Hilbert
space `H` (`Langlands.Analysis.OperatorExp.SkewSeries`). Its isometries `U Z` are defined by the
exponential series for `R ‖Z‖ < 1`. This module extends them to all `X ∈ L` by
`Ug X = U (X / n) ^ n` for any `n > R ‖X‖`; the choice of `n` does not matter (`Ug_eq`), by the
one-parameter law `SkewSeries.U_smul_comp`. The operators `Ug X`

* agree with `U X` for `R ‖X‖ < 1` (`Ug_of_lt_one`) and are isometric (`norm_Ug_apply`,
  `inner_Ug`);
* form one-parameter groups `Ug (s • X) * Ug (t • X) = Ug ((s + t) • X)` (`Ug_smul_mul`), so
  that `Ug X` is invertible with inverse `Ug (-X)`;
* satisfy `d/dt Ug (t • X) (ι v) = Ug (t • X) (ι (op X v))` for every `t` (`hasDerivAt_Ug_smul`);
* are jointly continuous in `(X, x)` (`continuous_Ug`);
* intertwine like the `U Z`: an operator `T` with `T ∘ U Z = U (θ Z) ∘ T` for small `Z`
  satisfies `T ∘ Ug X = Ug (θ X) ∘ T` (`mul_Ug_of_mul_Uc`).
-/

noncomputable section

set_option autoImplicit false

open scoped Topology InnerProductSpace
open Filter

namespace Langlands.Analysis.OperatorExp.SkewSeries

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
  {V : Type*} [AddCommGroup V] [Module ℂ V] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] (S : SkewSeries L V H)

/-- The isometry `U Z` as a continuous linear operator. -/
abbrev Uc (Z : L) : H →L[ℂ] H := (S.U Z).toContinuousLinearMap

omit [FiniteDimensional ℝ L] in
theorem Uc_apply (Z : L) (x : H) : S.Uc Z x = S.U Z x := rfl

theorem Uc_pow_apply {Z : L} (m : ℕ) (hm : S.R * ‖Z‖ * m < 1) (x : H) :
    (S.Uc Z ^ m) x = S.U ((m : ℝ) • Z) x := by
  induction m with
  | zero => simp [S.U_zero_apply]
  | succ m ih =>
    have hR : 0 ≤ S.R * ‖Z‖ := mul_nonneg S.R_pos.le (norm_nonneg Z)
    have hm' : S.R * ‖Z‖ * m < 1 := by
      have : S.R * ‖Z‖ * m ≤ S.R * ‖Z‖ * ((m + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left (by push_cast; linarith) hR
      linarith
    rw [pow_succ', mul_apply_eq_comp, ih hm', Uc_apply]
    have h := S.U_smul_comp Z (s := 1) (t := m) (by
      rw [abs_one, Nat.abs_cast]
      push_cast at hm ⊢
      linarith)
    rw [one_smul] at h
    rw [h, show ((m + 1 : ℕ) : ℝ) = 1 + m by push_cast; ring]

/-- The number of factors used to define `Ug X`. -/
def nG (X : L) : ℕ := ⌈S.R * ‖X‖⌉₊ + 1

omit [FiniteDimensional ℝ L] [CompleteSpace H] in
theorem lt_nG (X : L) : S.R * ‖X‖ < S.nG X := by
  unfold nG
  push_cast
  linarith [Nat.le_ceil (S.R * ‖X‖)]

/-- **`exp X` for every `X`**: `U (X / n) ^ n`, for `n > R ‖X‖`. -/
def Ug (X : L) : H →L[ℂ] H := S.Uc (((S.nG X : ℕ) : ℝ)⁻¹ • X) ^ S.nG X

theorem Uc_pow_eq_mul {X : L} {n : ℕ} (hn : S.R * ‖X‖ < n) {m : ℕ} (hm : 0 < m) :
    S.Uc ((n : ℝ)⁻¹ • X) ^ n = S.Uc (((n * m : ℕ) : ℝ)⁻¹ • X) ^ (n * m) := by
  have hR : 0 ≤ S.R * ‖X‖ := mul_nonneg S.R_pos.le (norm_nonneg X)
  have hn0 : (0 : ℝ) < n := hR.trans_lt hn
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hbound : S.R * ‖((n * m : ℕ) : ℝ)⁻¹ • X‖ * m < 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast]
    push_cast
    calc S.R * (((n : ℝ) * m)⁻¹ * ‖X‖) * m = S.R * ‖X‖ / n := by field_simp
      _ < 1 := (div_lt_one hn0).mpr hn
  have hc : (m : ℝ) * ((n * m : ℕ) : ℝ)⁻¹ = (n : ℝ)⁻¹ := by
    push_cast
    field_simp
  have key : S.Uc ((n : ℝ)⁻¹ • X) = S.Uc (((n * m : ℕ) : ℝ)⁻¹ • X) ^ m := by
    ext x
    rw [S.Uc_pow_apply m hbound x, smul_smul, hc, Uc_apply]
  rw [key, ← pow_mul, mul_comm m n]

/-- `Ug X = U (X / n) ^ n` for every `n > R ‖X‖`. -/
theorem Ug_eq {X : L} {n : ℕ} (hn : S.R * ‖X‖ < n) : S.Ug X = S.Uc ((n : ℝ)⁻¹ • X) ^ n := by
  have hR : 0 ≤ S.R * ‖X‖ := mul_nonneg S.R_pos.le (norm_nonneg X)
  have hn0 : 0 < n := by exact_mod_cast hR.trans_lt hn
  have h0 : 0 < S.nG X := Nat.succ_pos _
  rw [Ug, S.Uc_pow_eq_mul (S.lt_nG X) hn0, S.Uc_pow_eq_mul hn h0, mul_comm n]

theorem Ug_of_lt_one {X : L} (hX : S.R * ‖X‖ < 1) : S.Ug X = S.Uc X := by
  rw [S.Ug_eq (n := 1) (by simpa using hX)]
  simp

@[simp]
theorem Ug_zero : S.Ug 0 = 1 := by
  rw [S.Ug_of_lt_one (by simp)]
  ext x
  simp [S.U_zero_apply]

omit [FiniteDimensional ℝ L] in
theorem norm_Uc_pow_apply (Z : L) (n : ℕ) (x : H) : ‖(S.Uc Z ^ n) x‖ = ‖x‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, Uc_apply, LinearIsometry.norm_map, ih]

omit [FiniteDimensional ℝ L] in
theorem inner_Uc_pow (Z : L) (n : ℕ) (x y : H) :
    ⟪(S.Uc Z ^ n) x, (S.Uc Z ^ n) y⟫_ℂ = ⟪x, y⟫_ℂ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, Uc_apply,
      Uc_apply, S.inner_U, ih]

omit [FiniteDimensional ℝ L] in
theorem norm_Ug_apply (X : L) (x : H) : ‖S.Ug X x‖ = ‖x‖ := S.norm_Uc_pow_apply _ _ x

omit [FiniteDimensional ℝ L] in
theorem inner_Ug (X : L) (x y : H) : ⟪S.Ug X x, S.Ug X y⟫_ℂ = ⟪x, y⟫_ℂ :=
  S.inner_Uc_pow _ _ x y

/-- **One-parameter law** for all `s, t`. -/
theorem Ug_smul_mul (X : L) (s t : ℝ) : S.Ug (s • X) * S.Ug (t • X) = S.Ug ((s + t) • X) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (S.R * ‖X‖ * (|s| + |t|))
  have hR : 0 ≤ S.R * ‖X‖ := mul_nonneg S.R_pos.le (norm_nonneg X)
  have hn0 : (0 : ℝ) < n := (mul_nonneg hR (by positivity)).trans_lt hn
  have hb : ∀ c : ℝ, |c| ≤ |s| + |t| → S.R * ‖c • X‖ < n := fun c hc => by
    rw [norm_smul, Real.norm_eq_abs]
    calc S.R * (|c| * ‖X‖) = S.R * ‖X‖ * |c| := by ring
      _ ≤ S.R * ‖X‖ * (|s| + |t|) := mul_le_mul_of_nonneg_left hc hR
      _ < n := hn
  rw [S.Ug_eq (hb s (le_add_of_nonneg_right (abs_nonneg t))),
    S.Ug_eq (hb t (le_add_of_nonneg_left (abs_nonneg s))), S.Ug_eq (hb (s + t) (abs_add_le s t))]
  set Z : L := (n : ℝ)⁻¹ • X with hZdef
  have hZ : S.R * ‖Z‖ * (|s| + |t|) < 1 := by
    rw [hZdef, norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast]
    calc S.R * ((n : ℝ)⁻¹ * ‖X‖) * (|s| + |t|) = S.R * ‖X‖ * (|s| + |t|) / n := by
          field_simp
      _ < 1 := (div_lt_one hn0).mpr hn
  have e : ∀ c : ℝ, (n : ℝ)⁻¹ • (c • X) = c • Z := fun c => smul_comm _ _ _
  rw [e s, e t, e (s + t)]
  have hab : S.Uc (s • Z) * S.Uc (t • Z) = S.Uc ((s + t) • Z) := by
    ext x
    exact S.U_smul_comp Z hZ x
  have hba : S.Uc (t • Z) * S.Uc (s • Z) = S.Uc ((s + t) • Z) := by
    ext x
    rw [add_comm s t]
    exact S.U_smul_comp Z (by rwa [add_comm]) x
  have hcomm : Commute (S.Uc (s • Z)) (S.Uc (t • Z)) := hab.trans hba.symm
  rw [← hcomm.mul_pow, hab]

theorem Ug_neg_mul (X : L) : S.Ug (-X) * S.Ug X = 1 := by
  have h := S.Ug_smul_mul X (-1) 1
  rwa [neg_one_smul, one_smul, show (-1 + 1 : ℝ) = 0 by norm_num, zero_smul, Ug_zero] at h

theorem Ug_mul_neg (X : L) : S.Ug X * S.Ug (-X) = 1 := by
  have h := S.Ug_smul_mul X 1 (-1)
  rwa [neg_one_smul, one_smul, show (1 + -1 : ℝ) = 0 by norm_num, zero_smul, Ug_zero] at h

/-- The derivative of `s ↦ Ug (s • X) (ι v)` at every `t`. -/
theorem hasDerivAt_Ug_smul (X : L) (u : V) (t : ℝ) :
    HasDerivAt (fun s : ℝ => S.Ug (s • X) (S.ι u)) (S.Ug (t • X) (S.ι (S.op X u))) t := by
  have h0' : HasDerivAt (fun h : ℝ => S.U (h • X) (S.ι u)) (S.ι (S.op X u)) (t - t) := by
    rw [sub_self]
    exact S.hasDerivAt_U_smul_zero X u
  have h1 := ((S.Ug (t • X)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
    (h0'.comp_sub_const t t)
  refine h1.congr_of_eventuallyEq ?_
  have hc : ContinuousAt (fun s : ℝ => S.R * ‖(s - t) • X‖) t :=
    continuousAt_const.mul
      (((continuous_id.sub continuous_const).smul continuous_const).norm.continuousAt)
  have h01 : S.R * ‖(t - t) • X‖ < 1 := by simp
  filter_upwards [hc.eventually_lt continuousAt_const h01] with s hs
  show S.Ug (s • X) (S.ι u) = S.Ug (t • X) (S.U ((s - t) • X) (S.ι u))
  rw [← Uc_apply, ← S.Ug_of_lt_one hs, ← mul_apply_eq_comp, S.Ug_smul_mul,
    show t + (s - t) = s by ring]

/-- **Intertwining**: if `T ∘ U Z = U (θ Z) ∘ T` whenever `R ‖Z‖ < 1` and `R ‖θ Z‖ < 1`, then
`T ∘ Ug X = Ug (θ X) ∘ T` for all `X`. -/
theorem mul_Ug_of_mul_Uc (T : H →L[ℂ] H) (θ : L →ₗ[ℝ] L)
    (h : ∀ Z : L, S.R * ‖Z‖ < 1 → S.R * ‖θ Z‖ < 1 → T * S.Uc Z = S.Uc (θ Z) * T) (X : L) :
    T * S.Ug X = S.Ug (θ X) * T := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max (S.R * ‖X‖) (S.R * ‖θ X‖))
  have h1 : S.R * ‖X‖ < n := (le_max_left _ _).trans_lt hn
  have h2 : S.R * ‖θ X‖ < n := (le_max_right _ _).trans_lt hn
  have hn0 : (0 : ℝ) < n := (mul_nonneg S.R_pos.le (norm_nonneg X)).trans_lt h1
  have hs : ∀ Y : L, S.R * ‖Y‖ < n → S.R * ‖(n : ℝ)⁻¹ • Y‖ < 1 := fun Y hY => by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast]
    calc S.R * ((n : ℝ)⁻¹ * ‖Y‖) = S.R * ‖Y‖ / n := by field_simp
      _ < 1 := (div_lt_one hn0).mpr hY
  have hsc : SemiconjBy T (S.Uc ((n : ℝ)⁻¹ • X)) (S.Uc ((n : ℝ)⁻¹ • θ X)) := by
    have := h _ (hs X h1) (by rw [map_smul]; exact hs _ h2)
    rwa [map_smul] at this
  rw [S.Ug_eq h1, S.Ug_eq h2]
  exact hsc.pow_right n

omit [FiniteDimensional ℝ L] [CompleteSpace H] in
/-- A family of isometries that is continuous on `ι V` is jointly continuous. -/
theorem continuousAt_apply_of_isometry {P : Type*} [TopologicalSpace P] (F : P → H →ₗᵢ[ℂ] H)
    {p₀ : P} (h : ∀ v, ContinuousAt (fun p => F p (S.ι v)) p₀) (y₀ : H) :
    ContinuousAt (fun q : P × H => F q.1 q.2) (p₀, y₀) := by
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨v, hv⟩ : ∃ v, dist y₀ (S.ι v) < ε / 4 := by
    obtain ⟨_, ⟨v, rfl⟩, hv⟩ := Metric.mem_closure_iff.mp (S.denseRange y₀) (ε / 4) (by positivity)
    exact ⟨v, hv⟩
  have h1 := Metric.tendsto_nhds.mp ((h v).comp (continuousAt_fst (p := (p₀, y₀)))) (ε / 4)
    (by positivity)
  have h2 := Metric.tendsto_nhds.mp (continuousAt_snd (p := (p₀, y₀))) (ε / 4) (by positivity)
  filter_upwards [h1, h2] with q hq1 hq2
  simp only [Function.comp_apply] at hq1 hq2 ⊢
  have e1 : dist (F q.1 q.2) (F q.1 (S.ι v)) = dist q.2 (S.ι v) := (F q.1).isometry.dist_eq _ _
  have e2 : dist (F p₀ (S.ι v)) (F p₀ y₀) = dist (S.ι v) y₀ := (F p₀).isometry.dist_eq _ _
  have h3 : dist q.2 (S.ι v) ≤ dist q.2 y₀ + dist y₀ (S.ι v) := dist_triangle _ _ _
  have h4 := dist_triangle4 (F q.1 q.2) (F q.1 (S.ι v)) (F p₀ (S.ι v)) (F p₀ y₀)
  rw [e1, e2, dist_comm (S.ι v) y₀] at h4
  linarith

omit [FiniteDimensional ℝ L] in
/-- `(Z, x) ↦ U Z x` is jointly continuous on `R ‖Z‖ < 1`. -/
theorem continuousAt_U {Z₀ : L} (hZ₀ : S.R * ‖Z₀‖ < 1) (y₀ : H) :
    ContinuousAt (fun q : L × H => S.U q.1 q.2) (Z₀, y₀) := by
  refine S.continuousAt_apply_of_isometry S.U (fun v => ?_) y₀
  have hc : ContinuousAt (fun Z : L => S.ser Z v) Z₀ :=
    (hasFDerivAt_opExp S.R_pos S.bound v hZ₀).continuousAt
  have hball : ∀ᶠ Z in 𝓝 Z₀, S.R * ‖Z‖ < 1 :=
    (continuousAt_const.mul continuous_norm.continuousAt).eventually_lt continuousAt_const hZ₀
  exact hc.congr (hball.mono fun Z hZ => (S.U_ι hZ v).symm)

omit [FiniteDimensional ℝ L] in
theorem continuousAt_Uc_pow {Z₀ : L} (hZ₀ : S.R * ‖Z₀‖ < 1) (k : ℕ) (y₀ : H) :
    ContinuousAt (fun q : L × H => (S.Uc q.1 ^ k) q.2) (Z₀, y₀) := by
  induction k generalizing y₀ with
  | zero =>
    simp only [pow_zero, one_apply_eq_self]
    exact continuousAt_snd
  | succ k ih =>
    have hg : ContinuousAt (fun q : L × H => (q.1, (S.Uc q.1 ^ k) q.2)) (Z₀, y₀) :=
      continuousAt_fst.prodMk (ih y₀)
    have := (S.continuousAt_U hZ₀ ((S.Uc Z₀ ^ k) y₀)).comp_of_eq hg rfl
    refine this.congr (Eventually.of_forall fun q => ?_)
    simp only [Function.comp_apply]
    rw [pow_succ', mul_apply_eq_comp, Uc_apply]

/-- `(X, x) ↦ Ug X x` is jointly continuous. -/
theorem continuous_Ug : Continuous fun q : L × H => S.Ug q.1 q.2 := by
  refine continuous_iff_continuousAt.mpr fun ⟨X₀, y₀⟩ => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (S.R * ‖X₀‖)
  have hn0 : (0 : ℝ) < n := (mul_nonneg S.R_pos.le (norm_nonneg X₀)).trans_lt hn
  have hs : S.R * ‖(n : ℝ)⁻¹ • X₀‖ < 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast]
    calc S.R * ((n : ℝ)⁻¹ * ‖X₀‖) = S.R * ‖X₀‖ / n := by field_simp
      _ < 1 := (div_lt_one hn0).mpr hn
  have hg : ContinuousAt (fun q : L × H => ((n : ℝ)⁻¹ • q.1, q.2)) (X₀, y₀) :=
    (continuousAt_fst.const_smul _).prodMk continuousAt_snd
  have hc := (S.continuousAt_Uc_pow hs n y₀).comp_of_eq hg rfl
  have hev : ∀ᶠ q : L × H in 𝓝 (X₀, y₀), S.R * ‖q.1‖ < n :=
    (continuousAt_const.mul continuousAt_fst.norm).eventually_lt continuousAt_const hn
  refine hc.congr (hev.mono fun q hq => ?_)
  simp only [Function.comp_apply]
  rw [S.Ug_eq hq]

end Langlands.Analysis.OperatorExp.SkewSeries

/-! ## The near-diagonal law for a linear real reductive group -/

namespace Langlands.RealReductive.GlobalExponential

open RealReductiveGroup Langlands.Analysis Langlands.Analysis.OperatorExp Langlands.LinearLieGroup

attribute [local instance 100] LieRing.ofAssociativeRing

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

/-- `exp (a • y) * exp (b • y) = exp ((a + b) • y)`. -/
theorem exp_smul_mul_exp_smul (y : 𝔸) (a b : ℝ) :
    NormedSpace.exp (a • y) * NormedSpace.exp (b • y) = NormedSpace.exp ((a + b) • y) := by
  rw [add_smul, exp_add_of_commute' ((Commute.refl y).smul_left a |>.smul_right b)]

/-- Near `1`, the local logarithm of an element of the image of `G` lies in `𝔤`. -/
theorem exists_nhds_log_mem : ∃ O ∈ 𝓝 (1 : 𝔸), O ⊆ (expPartialHomeomorph 𝔸).target ∧
    ∀ u : 𝔸ˣ, u ∈ R.toUnits.range → (u : 𝔸) ∈ O →
      (expPartialHomeomorph 𝔸).symm u ∈ R.lieAlgebra := by
  set e := expPartialHomeomorph 𝔸
  obtain ⟨U, hUo, hU0, -, hUmem⟩ := R.isExpLieAlgebra.exists_nhds
  refine ⟨e.target ∩ e.symm ⁻¹' U, ?_, Set.inter_subset_left, fun u hu hO => ?_⟩
  · refine (e.isOpen_inter_preimage_symm hUo).mem_nhds
      ⟨one_mem_expPartialHomeomorph_target 𝔸, ?_⟩
    rw [Set.mem_preimage, expPartialHomeomorph_symm_one]
    exact hU0
  · refine hUmem _ hO.2 ?_
    have : expUnit 𝔸 (e.symm u) = u := Units.ext (by rw [coe_expUnit]; exact e.right_inv hO.1)
    rw [this]
    exact hu

/-- `exp (-Y) exp W` as a unit in the image of `G`. -/
theorem expUnit_mul_mem (Y W : R.lieAlgebra) (a b : ℝ) :
    expUnit 𝔸 (a • (Y : 𝔸)) * expUnit 𝔸 (b • (W : 𝔸)) ∈ R.toUnits.range :=
  R.toUnits.range.mul_mem (R.isExpLieAlgebra.expUnit_mem _ (a • Y).2)
    (R.isExpLieAlgebra.expUnit_mem _ (b • W).2)

/-- The logarithm `log (exp (-Y) exp W)` near `W = Y`, as an element of `𝔤`. -/
def dl (Y W : R.lieAlgebra) : R.lieAlgebra :=
  subspaceProj R.lieAlgebra.toSubmodule ((expPartialHomeomorph 𝔸).symm
    (NormedSpace.exp (-(Y : 𝔸)) * NormedSpace.exp (W : 𝔸)))

theorem continuous_exp_mul_exp (Y : R.lieAlgebra) (a b : ℝ) :
    Continuous fun W : R.lieAlgebra =>
      NormedSpace.exp (a • (Y : 𝔸)) * NormedSpace.exp (b • (W : 𝔸)) :=
  continuous_const.mul ((contDiff_exp 𝔸 (n := 0)).continuous.comp
    (continuous_subtype_val.const_smul b))

/-- For `W` near `Y`, `exp (-Y) exp W` is in the domain of the logarithm, and `dl Y W` is its
logarithm. -/
theorem eventually_dl (Y : R.lieAlgebra) : ∀ᶠ W : R.lieAlgebra in 𝓝 Y,
    NormedSpace.exp (-(Y : 𝔸)) * NormedSpace.exp (W : 𝔸) ∈ (expPartialHomeomorph 𝔸).target ∧
    ((dl R Y W : R.lieAlgebra) : 𝔸) =
      (expPartialHomeomorph 𝔸).symm (NormedSpace.exp (-(Y : 𝔸)) * NormedSpace.exp (W : 𝔸)) := by
  obtain ⟨O, hO, hOt, hOmem⟩ := exists_nhds_log_mem R
  have hc := continuous_exp_mul_exp R Y (-1) 1
  have h1 : NormedSpace.exp ((-1 : ℝ) • (Y : 𝔸)) * NormedSpace.exp ((1 : ℝ) • (Y : 𝔸)) = 1 := by
    rw [exp_smul_mul_exp_smul, show (-1 + 1 : ℝ) = 0 by norm_num, zero_smul, NormedSpace.exp_zero]
  have hev := (hc.tendsto Y).eventually (h1 ▸ hO : O ∈ 𝓝 _)
  filter_upwards [hev] with W hW
  simp only [neg_one_smul, one_smul] at hW
  refine ⟨hOt hW, subspaceProj_of_mem ?_⟩
  have hu := expUnit_mul_mem R Y W (-1) 1
  have hval : ((expUnit 𝔸 ((-1 : ℝ) • (Y : 𝔸)) * expUnit 𝔸 ((1 : ℝ) • (W : 𝔸)) : 𝔸ˣ) : 𝔸) =
      NormedSpace.exp (-(Y : 𝔸)) * NormedSpace.exp (W : 𝔸) := by
    rw [Units.val_mul, coe_expUnit, coe_expUnit, neg_one_smul, one_smul]
  have := hOmem _ hu (hval ▸ hW)
  rwa [hval] at this

/-- `dl Y W → 0` as `W → Y`. -/
theorem tendsto_dl (Y : R.lieAlgebra) : Tendsto (dl R Y) (𝓝 Y) (𝓝 0) := by
  set e := expPartialHomeomorph 𝔸
  have hc := continuous_exp_mul_exp R Y (-1) 1
  have h1 : NormedSpace.exp ((-1 : ℝ) • (Y : 𝔸)) * NormedSpace.exp ((1 : ℝ) • (Y : 𝔸)) = 1 := by
    rw [exp_smul_mul_exp_smul, show (-1 + 1 : ℝ) = 0 by norm_num, zero_smul, NormedSpace.exp_zero]
  have hs : ContinuousAt e.symm 1 := e.continuousAt_symm (one_mem_expPartialHomeomorph_target 𝔸)
  have h2 : Tendsto (fun W : R.lieAlgebra =>
      e.symm (NormedSpace.exp (-(Y : 𝔸)) * NormedSpace.exp (W : 𝔸))) (𝓝 Y) (𝓝 (e.symm 1)) := by
    have := hs.tendsto.comp (h1 ▸ hc.tendsto Y)
    simpa only [neg_one_smul, one_smul, Function.comp_def] using this
  rw [expPartialHomeomorph_symm_one] at h2
  have h3 := ((subspaceProj R.lieAlgebra.toSubmodule).continuous.tendsto 0).comp h2
  rw [map_zero] at h3
  exact h3

variable {V : Type w} [AddCommGroup V] [Module ℂ V] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **The near-diagonal law.** For a skew series on `𝔤` whose bracket is the commutator,
`Ug W = Ug Y ∘ U (log (exp (-Y) exp W))` for `W` near `Y`. -/
theorem eventually_Ug_eq (S : SkewSeries R.lieAlgebra V H)
    (hbr : ∀ X Y : R.lieAlgebra, ((S.br X Y : R.lieAlgebra) : 𝔸) = (X : 𝔸) * Y - Y * X)
    (Y : R.lieAlgebra) : ∀ᶠ W in 𝓝 Y, S.Ug W = S.Ug Y * S.Uc (dl R Y W) := by
  set e := expPartialHomeomorph 𝔸 with he
  set P := subspaceProj R.lieAlgebra.toSubmodule with hP
  obtain ⟨δL, hδL, hlaw⟩ := LocalGroupLaw.exists_localLaw R S hbr
  obtain ⟨ε', hε', hε'le, -, δ₂, hδ₂, hδ₂ε', hlog⟩ := LocalGroupLaw.exists_delta_log_mem R hδL
  obtain ⟨O, hO, hOt, hOmem⟩ := exists_nhds_log_mem R
  obtain ⟨N, hN⟩ := exists_nat_gt (max (S.R * ‖Y‖) (‖Y‖ / δ₂))
  have hNY : S.R * ‖Y‖ < N := (le_max_left _ _).trans_lt hN
  have hN0 : (0 : ℝ) < N := (mul_nonneg S.R_pos.le (norm_nonneg Y)).trans_lt hNY
  have hNd : ‖Y‖ < N * δ₂ := by
    have := (le_max_right _ _).trans_lt hN
    rwa [div_lt_iff₀ hδ₂] at this
  -- the neighbourhood `O'` of `1`
  set O' : Set 𝔸 := O ∩ (e.target ∩ e.symm ⁻¹' Metric.ball 0 δ₂) with hO'
  have hO'1 : O' ∈ 𝓝 (1 : 𝔸) := by
    refine Filter.inter_mem hO ((e.isOpen_inter_preimage_symm Metric.isOpen_ball).mem_nhds
      ⟨one_mem_expPartialHomeomorph_target 𝔸, ?_⟩)
    rw [Set.mem_preimage, expPartialHomeomorph_symm_one]
    exact Metric.mem_ball_self hδ₂
  let c : ℕ → R.lieAlgebra → 𝔸 := fun k W =>
    NormedSpace.exp (((k : ℝ) / N) • (-(Y : 𝔸))) * NormedSpace.exp (((k : ℝ) / N) • (W : 𝔸))
  have hcY : ∀ k, c k Y = 1 := fun k => by
    simp only [c]
    rw [smul_neg, ← neg_smul, exp_smul_mul_exp_smul, neg_add_cancel, zero_smul,
      NormedSpace.exp_zero]
  have hcev : ∀ k : Fin (N + 1), ∀ᶠ W in 𝓝 Y, c k W ∈ O' := fun k => by
    have hc : Continuous (c k) := by
      simpa only [c, smul_neg, ← neg_smul] using continuous_exp_mul_exp R Y (-((k : ℝ) / N)) _
    exact (hc.tendsto Y).eventually ((hcY k).symm ▸ hO'1)
  have hnorm : ∀ᶠ W : R.lieAlgebra in 𝓝 Y, S.R * ‖W‖ < N ∧ ‖W‖ < N * δ₂ :=
    ((continuousAt_const.mul continuous_norm.continuousAt).eventually_lt continuousAt_const
      hNY).and (continuous_norm.continuousAt.eventually_lt continuousAt_const hNd)
  filter_upwards [hnorm, Filter.eventually_all.mpr hcev] with W ⟨hWR, hWd⟩ hWc
  have hsmall : ∀ X : R.lieAlgebra, ‖X‖ < N * δ₂ → ‖(N : ℝ)⁻¹ • X‖ < δ₂ := fun X hX => by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast, inv_mul_lt_iff₀ hN0]
    exact hX
  have hY' : ‖(N : ℝ)⁻¹ • -Y‖ < δ₂ := hsmall _ (by rwa [norm_neg])
  have hW' : ‖(N : ℝ)⁻¹ • W‖ < δ₂ := hsmall _ hWd
  -- the logarithms `δ k = log (c k W)`
  let δ : ℕ → R.lieAlgebra := fun k => P (e.symm (c k W))
  have hδ : ∀ k ≤ N, ((δ k : R.lieAlgebra) : 𝔸) = e.symm (c k W) ∧ ‖δ k‖ < δ₂ ∧
      NormedSpace.exp ((δ k : R.lieAlgebra) : 𝔸) = c k W := by
    intro k hk
    have hk' := hWc ⟨k, Nat.lt_succ_of_le hk⟩
    have hmem : e.symm (c k W) ∈ R.lieAlgebra := by
      have hu := expUnit_mul_mem R (-Y) W ((k : ℝ) / N) ((k : ℝ) / N)
      have hval : ((expUnit 𝔸 (((k : ℝ) / N) • ((-Y : R.lieAlgebra) : 𝔸)) *
          expUnit 𝔸 (((k : ℝ) / N) • (W : 𝔸)) : 𝔸ˣ) : 𝔸) = c k W := by
        rw [Units.val_mul, coe_expUnit, coe_expUnit]
        rfl
      have := hOmem _ hu (hval ▸ hk'.1)
      rwa [hval] at this
    have hcoe : ((δ k : R.lieAlgebra) : 𝔸) = e.symm (c k W) := subspaceProj_of_mem hmem
    refine ⟨hcoe, ?_, ?_⟩
    · change ‖((δ k : R.lieAlgebra) : 𝔸)‖ < δ₂
      rw [hcoe, ← dist_zero_right]
      exact hk'.2.2
    · rw [hcoe]
      exact e.right_inv hk'.2.1
  set A := S.Uc ((N : ℝ)⁻¹ • -Y) with hA
  set B := S.Uc ((N : ℝ)⁻¹ • W) with hB
  have hind : ∀ k ≤ N, A ^ k * B ^ k = S.Uc (δ k) := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : δ 0 = 0 := by
        simp only [δ, c, Nat.cast_zero, zero_div, zero_smul, NormedSpace.exp_zero, mul_one, he,
          expPartialHomeomorph_symm_one, map_zero]
      rw [h0, pow_zero, pow_zero, mul_one]
      ext x
      simp [S.U_zero_apply]
    | succ k ih =>
      intro hk
      have hkN : k ≤ N := Nat.le_of_succ_le hk
      obtain ⟨hδc, hδn, hδe⟩ := hδ k hkN
      obtain ⟨-, hδn', hδe'⟩ := hδ (k + 1) hk
      obtain ⟨hT, hεn, hεmem⟩ := hlog _ _ ((N : ℝ)⁻¹ • -Y).2 (δ k).2 hY' hδn
      set ε : R.lieAlgebra := P (e.symm (NormedSpace.exp (((N : ℝ)⁻¹ • -Y : R.lieAlgebra) : 𝔸) *
        NormedSpace.exp ((δ k : R.lieAlgebra) : 𝔸))) with hεdef
      have hεc : ((ε : R.lieAlgebra) : 𝔸) = e.symm (NormedSpace.exp
          (((N : ℝ)⁻¹ • -Y : R.lieAlgebra) : 𝔸) * NormedSpace.exp ((δ k : R.lieAlgebra) : 𝔸)) :=
        subspaceProj_of_mem hεmem
      have hεe : NormedSpace.exp ((ε : R.lieAlgebra) : 𝔸) = NormedSpace.exp
          (((N : ℝ)⁻¹ • -Y : R.lieAlgebra) : 𝔸) * NormedSpace.exp ((δ k : R.lieAlgebra) : 𝔸) := by
        rw [hεc]
        exact e.right_inv hT
      have hεn' : ‖ε‖ < δL := by
        change ‖((ε : R.lieAlgebra) : 𝔸)‖ < δL
        rw [hεc]
        exact hεn.trans_le hε'le
      have hδ₂L : δ₂ ≤ δL := hδ₂ε'.trans hε'le
      have h1 : A * S.Uc (δ k) = S.Uc ε := by
        ext x
        exact hlaw _ _ _ (hY'.trans_le hδ₂L) (hδn.trans_le hδ₂L) hεn' hεe x
      have h2 : S.Uc ε * B = S.Uc (δ (k + 1)) := by
        ext x
        refine hlaw _ _ _ hεn' (hW'.trans_le hδ₂L) (hδn'.trans_le hδ₂L) ?_ x
        rw [hδe', hεe, hδe]
        simp only [c]
        have eY : (((N : ℝ)⁻¹ • -Y : R.lieAlgebra) : 𝔸) = (N : ℝ)⁻¹ • (-(Y : 𝔸)) := rfl
        have eW : (((N : ℝ)⁻¹ • W : R.lieAlgebra) : 𝔸) = (N : ℝ)⁻¹ • (W : 𝔸) := rfl
        have hs1 : ((k + 1 : ℕ) : ℝ) / N = (N : ℝ)⁻¹ + k / N := by
          rw [Nat.cast_succ, add_div, add_comm, one_div]
        have hs2 : ((k + 1 : ℕ) : ℝ) / N = k / N + (N : ℝ)⁻¹ := by
          rw [Nat.cast_succ, add_div, one_div]
        rw [eY, eW, mul_assoc, mul_assoc, ← mul_assoc (NormedSpace.exp (((N : ℝ)⁻¹) • _)),
          exp_smul_mul_exp_smul, exp_smul_mul_exp_smul, ← hs1, ← hs2]
      rw [pow_succ', pow_succ, mul_assoc, ← mul_assoc (A ^ k), ih hkN, ← mul_assoc, h1, h2]
  have hfin := hind N le_rfl
  have hδN : δ N = dl R Y W := by
    simp only [δ, c, dl, div_self hN0.ne', one_smul, he, hP]
  rw [hA, hB, ← S.Ug_eq (by rwa [norm_neg]), ← S.Ug_eq hWR, hδN] at hfin
  rw [← hfin, ← mul_assoc, S.Ug_mul_neg, one_mul]

end Langlands.RealReductive.GlobalExponential

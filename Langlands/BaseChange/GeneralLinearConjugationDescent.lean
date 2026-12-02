import Langlands.BaseChange.TwistedUpperRadicalHaar
import Langlands.BaseChange.TwistedOrbitalFibreIntegration
import Langlands.BaseChange.EllipticSchwartzOrbitalContinuityReduction
import Langlands.Representation.Jacquet.SlopeDiscriminant
import Langlands.BaseChange.WeylTorusOrbitalSection

/-!
# Two-block descent for conjugation integrals on `GL_n(F)`

For a standard block parabolic `P = M U` of `GL_n(F)` with at most two blocks,
`lintegral_conj_leviEmbedding_le` bounds `∫_G ξ(y⁻¹ t y) (1 + σ(y))^(-(d + d')) dy` for `t ∈ M`
by `|D_rel(t)|^(-1/2)` times an integral over `M`, given a constant-term estimate on `M`. It uses
the Iwasawa decomposition `dg = dm du dk`, height comparisons for Levi and unipotent factors, and
the change of variables `u ↦ t⁻¹ u⁻¹ t u` on the unipotent radical. See the paired Markdown.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace Langlands.BaseChange

open GeneralLinear TraceFormula

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}

section Heights

/-- Integral matrices have entries of absolute value at most one. -/
theorem entryNorm_le_one_of_mem_integralGL {k : GeneralLinear n F}
    (hk : k ∈ TwistedVanDijk.integralGL F n) :
    entryNorm F n (k : Matrix (Fin n) (Fin n) F) ≤ 1 ∧
      entryNorm F n ((k⁻¹ : GeneralLinear n F) : Matrix (Fin n) (Fin n) F) ≤ 1 := by
  rw [TwistedVanDijk.integralGL, GeneralLinearGroup.mem_integralSubgroup] at hk
  have h (x : F) (hx : x ∈ (ValuativeRel.valuation F).integer) :
      LocalField.residueNormalizedAbsoluteValue F x ≤ 1 := by
    have := Jacquet.residueNormalizedAbsoluteValue_le_of_valuation_le (F := F) (x := x) (y := 1)
      (by rw [map_one]; exact hx)
    rwa [map_one] at this
  exact ⟨entryNorm_le zero_le_one fun i j => h _ (hk.1 i j),
    entryNorm_le zero_le_one fun i j => h _ (hk.2 i j)⟩

/-- The height is invariant under right multiplication by `GL_n(𝒪)`. -/
theorem matrixHeight_mul_of_mem_integralGL (g : GeneralLinear n F) {k : GeneralLinear n F}
    (hk : k ∈ TwistedVanDijk.integralGL F n) :
    matrixHeight F n (g * k) = matrixHeight F n g :=
  matrixHeight_mul_of_entryNorm_le_one g k (entryNorm_le_one_of_mem_integralGL hk).1
    (entryNorm_le_one_of_mem_integralGL hk).2

variable (B : BlockShape n)

/-- The block diagonal part of a parabolic element: every entry of `lev(m)` is bounded by the
corresponding entry of `lev(m) u` for `u` in the unipotent radical. -/
theorem abs_leviEmbedding_apply_le_mul (m : B.Levi F) {u : GeneralLinear n F}
    (hu : u ∈ B.unipotentSubgroup F) (x z : Fin n) :
    LocalField.residueNormalizedAbsoluteValue F (B.leviEmbedding F m x z) ≤
      LocalField.residueNormalizedAbsoluteValue F ((B.leviEmbedding F m * u) x z) := by
  obtain ⟨⟨i, a⟩, rfl⟩ := B.indexEquiv.surjective x
  obtain ⟨⟨j, b⟩, rfl⟩ := B.indexEquiv.surjective z
  by_cases hij : i = j
  · subst hij
    have hu' := ((B.mem_unipotentSubgroup_iff F u).mp hu).2
    have hrow : ((B.leviEmbedding F m * u : GeneralLinear n F) : Matrix (Fin n) (Fin n) F)
        (B.index i a) (B.index i b) = B.leviEmbedding F m (B.index i a) (B.index i b) := by
      rw [Units.val_mul, Matrix.mul_apply]
      rw [← B.indexEquiv.sum_comp]
      rw [Fintype.sum_sigma]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single b]
        · change B.leviEmbedding F m (B.index i a) (B.index i b) * u (B.index i b) (B.index i b) = _
          rw [hu' i b b]; simp
        · intro c _ hc
          change B.leviEmbedding F m (B.index i a) (B.index i c) * u (B.index i c) (B.index i b) = 0
          rw [hu' i c b]; simp [hc]
        · simp
      · intro k _ hk
        refine Finset.sum_eq_zero fun c _ => ?_
        change B.leviEmbedding F m (B.index i a) (B.index k c) * _ = 0
        rw [B.leviEmbedding_apply_ne F m a c (Ne.symm hk), zero_mul]
      · simp
    change _ ≤ LocalField.residueNormalizedAbsoluteValue F
      (((B.leviEmbedding F m * u : GeneralLinear n F) : Matrix (Fin n) (Fin n) F)
        (B.index i a) (B.index i b))
    rw [hrow]
    rfl
  · change LocalField.residueNormalizedAbsoluteValue F
      (B.leviEmbedding F m (B.index i a) (B.index j b)) ≤ _
    rw [B.leviEmbedding_apply_ne F m a b hij, map_zero]
    exact AbsoluteValue.nonneg _ _

/-- The same comparison for `u lev(m)`. -/
theorem abs_leviEmbedding_apply_le_mul_left (m : B.Levi F) {u : GeneralLinear n F}
    (hu : u ∈ B.unipotentSubgroup F) (x z : Fin n) :
    LocalField.residueNormalizedAbsoluteValue F (B.leviEmbedding F m x z) ≤
      LocalField.residueNormalizedAbsoluteValue F ((u * B.leviEmbedding F m) x z) := by
  obtain ⟨⟨i, a⟩, rfl⟩ := B.indexEquiv.surjective x
  obtain ⟨⟨j, b⟩, rfl⟩ := B.indexEquiv.surjective z
  by_cases hij : i = j
  · subst hij
    have hu' := ((B.mem_unipotentSubgroup_iff F u).mp hu).2
    have hrow : ((u * B.leviEmbedding F m : GeneralLinear n F) : Matrix (Fin n) (Fin n) F)
        (B.index i a) (B.index i b) = B.leviEmbedding F m (B.index i a) (B.index i b) := by
      rw [Units.val_mul, Matrix.mul_apply]
      rw [← B.indexEquiv.sum_comp]
      rw [Fintype.sum_sigma]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single a]
        · change u (B.index i a) (B.index i a) * B.leviEmbedding F m (B.index i a) (B.index i b) = _
          rw [hu' i a a]; simp
        · intro c _ hc
          change u (B.index i a) (B.index i c) * B.leviEmbedding F m (B.index i c) (B.index i b) = 0
          rw [hu' i a c]; simp [Ne.symm hc]
        · simp
      · intro k _ hk
        refine Finset.sum_eq_zero fun c _ => ?_
        change _ * B.leviEmbedding F m (B.index k c) (B.index i b) = 0
        rw [B.leviEmbedding_apply_ne F m c b hk, mul_zero]
      · simp
    change _ ≤ LocalField.residueNormalizedAbsoluteValue F
      (((u * B.leviEmbedding F m : GeneralLinear n F) : Matrix (Fin n) (Fin n) F)
        (B.index i a) (B.index i b))
    rw [hrow]
    rfl
  · change LocalField.residueNormalizedAbsoluteValue F
      (B.leviEmbedding F m (B.index i a) (B.index j b)) ≤ _
    rw [B.leviEmbedding_apply_ne F m a b hij, map_zero]
    exact AbsoluteValue.nonneg _ _

/-- `σ(lev(m)) ≤ σ(lev(m) u)` for `u` in the unipotent radical. -/
theorem matrixHeight_leviEmbedding_le_mul (m : B.Levi F) {u : GeneralLinear n F}
    (hu : u ∈ B.unipotentSubgroup F) :
    matrixHeight F n (B.leviEmbedding F m) ≤ matrixHeight F n (B.leviEmbedding F m * u) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [matrixHeight_zero_dim]
  have hinv : (B.leviEmbedding F m * u)⁻¹ = u⁻¹ * B.leviEmbedding F m⁻¹ := by
    rw [mul_inv_rev, map_inv]
  have h1 : entryNorm F n ((B.leviEmbedding F m : GeneralLinear n F) : Matrix (Fin n) (Fin n) F) ≤
      entryNorm F n ((B.leviEmbedding F m * u : GeneralLinear n F) : Matrix (Fin n) (Fin n) F) :=
    entryNorm_le (entryNorm_nonneg _) fun x z =>
      (abs_leviEmbedding_apply_le_mul B m hu x z).trans (le_entryNorm _ x z)
  have h2 : entryNorm F n (((B.leviEmbedding F m)⁻¹ : GeneralLinear n F) :
        Matrix (Fin n) (Fin n) F) ≤
      entryNorm F n (((B.leviEmbedding F m * u)⁻¹ : GeneralLinear n F) :
        Matrix (Fin n) (Fin n) F) := by
    rw [hinv, ← map_inv]
    exact entryNorm_le (entryNorm_nonneg _) fun x z =>
      (abs_leviEmbedding_apply_le_mul_left B m⁻¹ (inv_mem hu) x z).trans (le_entryNorm _ x z)
  rw [matrixHeight, matrixHeight]
  exact Real.log_le_log (zero_lt_one.trans_le (one_le_max_entryNorm hn _))
    (max_le_max h1 h2)

/-- `σ(m_i) ≤ σ(lev(m))` for every block. -/
theorem matrixHeight_le_leviEmbedding (m : B.Levi F) (i : Fin B.length) :
    matrixHeight F (B.size i) (m i) ≤ matrixHeight F n (B.leviEmbedding F m) := by
  rcases Nat.eq_zero_or_pos (B.size i) with h0 | hpos
  · have : matrixHeight F (B.size i) (m i) = 0 := by
      rw [matrixHeight]
      have hA (A : Matrix (Fin (B.size i)) (Fin (B.size i)) F) : entryNorm F (B.size i) A = 0 := by
        rw [entryNorm]
        have : IsEmpty (Fin (B.size i)) := by rw [h0]; exact Fin.isEmpty'
        simp
      rw [hA, hA, max_self, Real.log_zero]
    rw [this]
    exact matrixHeight_nonneg _
  have hn : 0 < n := by
    have := B.indexEquiv ⟨i, ⟨0, hpos⟩⟩
    exact Fin.pos this
  have h1 : entryNorm F (B.size i) ((m i : GeneralLinear (B.size i) F) :
      Matrix (Fin (B.size i)) (Fin (B.size i)) F) ≤
      entryNorm F n ((B.leviEmbedding F m : GeneralLinear n F) : Matrix (Fin n) (Fin n) F) :=
    entryNorm_le (entryNorm_nonneg _) fun a b => by
      rw [← B.leviEmbedding_apply_same F m i a b]
      exact le_entryNorm _ _ _
  have h2 : entryNorm F (B.size i) (((m i)⁻¹ : GeneralLinear (B.size i) F) :
      Matrix (Fin (B.size i)) (Fin (B.size i)) F) ≤
      entryNorm F n (((B.leviEmbedding F m)⁻¹ : GeneralLinear n F) : Matrix (Fin n) (Fin n) F) :=
    entryNorm_le (entryNorm_nonneg _) fun a b => by
      rw [← map_inv, ← Pi.inv_apply, ← B.leviEmbedding_apply_same F m⁻¹ i a b]
      exact le_entryNorm _ _ _
  rw [matrixHeight, matrixHeight]
  exact Real.log_le_log (zero_lt_one.trans_le (one_le_max_entryNorm hpos _))
    (max_le_max h1 h2)

end Heights

section Weights

/-- The weight inequality of the descent: if `σ(m) ≤ σ(y)` and `σ(w) ≤ 2σ(y) + σ(t)`, then
`(1 + σ(y))^(-(d + d')) ≤ 2^d' (1 + σ(t))^d' (1 + σ(m))^(-d) (1 + σ(w))^(-d')`. -/
theorem one_add_rpow_neg_add_le {y m t w d d' : ℝ} (hm : 0 ≤ m) (hmy : m ≤ y) (ht : 0 ≤ t)
    (hw : 0 ≤ w) (hwy : w ≤ 2 * y + t) (hd : 0 ≤ d) (hd' : 0 ≤ d') :
    (1 + y) ^ (-(d + d')) ≤ 2 ^ d' * (1 + t) ^ d' * ((1 + m) ^ (-d) * (1 + w) ^ (-d')) := by
  have hy : 0 ≤ y := hm.trans hmy
  have hy' : 0 < 1 + y := by positivity
  have h1 : (1 + y) ^ (-d) ≤ (1 + m) ^ (-d) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (neg_nonpos.mpr hd)
  have h2 : (1 + y) ^ (-d') ≤ (2 * (1 + t)) ^ d' * (1 + w) ^ (-d') := by
    refine one_add_rpow_neg_le_of_le_mul hw hy hd' ?_
    nlinarith
  rw [Real.mul_rpow zero_le_two (by positivity)] at h2
  rw [neg_add, Real.rpow_add hy']
  calc (1 + y) ^ (-d) * (1 + y) ^ (-d')
      ≤ (1 + m) ^ (-d) * (2 ^ d' * (1 + t) ^ d' * (1 + w) ^ (-d')) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = _ := by ring

end Weights

section Descent

open TwistedVanDijk

attribute [local instance] LocalFieldTopology.t2Space
  LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
  TwistedVanDijk.unipotentSubgroup_secondCountable TwistedVanDijk.unipotentSubgroup_locallyCompact
  TwistedVanDijk.integralGL_compactSpace TwistedVanDijk.integralGL_secondCountable

variable (B : BlockShape n) [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]

set_option hygiene false in
local notation "δ" => LocalFieldData.leviModulus (LocalFieldData.ofInstances F) B

/-- **Change of variables along the radical fibre** (Library `map_twistedRadicalFibre_of_twistedConj`
with `E = F` and `σ = 1`): for `x = a⁻¹ d a` with `D_rel(d) ≠ 0`,
`∫_U g(u⁻¹ x u) du = |D_rel(d)|^(-1/2) δ(x)^(1/2) ∫_U g(x v) dv`. -/
theorem lintegral_radical_conj_eq (hB : B.length ≤ 2) (a d : B.Levi F)
    (hD : relativeParabolicDiscriminant B F d ≠ 0)
    (g : GeneralLinear n F → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ u : B.unipotentSubgroup F,
        g ((u : GeneralLinear n F)⁻¹ * B.leviEmbedding F (a⁻¹ * d * a) * u)
          ∂orbitalDescentRadicalHaar (E := F) B =
      (((NNReal.sqrt (residueAbsoluteNNReal F (relativeParabolicDiscriminant B F d)))⁻¹ *
          NNReal.sqrt (δ (a⁻¹ * d * a) : ℝ≥0) : ℝ≥0) : ℝ≥0∞) *
        ∫⁻ v : B.unipotentSubgroup F,
          g (B.leviEmbedding F (a⁻¹ * d * a) * v) ∂orbitalDescentRadicalHaar (E := F) B := by
  have hD' : twistedRelativeParabolicDiscriminant B (1 : F ≃ₐ[F] F) d ≠ 0 := by
    rwa [twistedRelativeParabolicDiscriminant_one]
  have hmap := map_twistedRadicalFibre_of_twistedConj (F := F) (E := F) (1 : F ≃ₐ[F] F) B
    isCyclicAlgebra_one hB a d hD'
  have ha : leviAut (1 : F ≃ₐ[F] F) B a = a := funext fun i => entrywiseAut_one_apply (a i)
  have hx : twistedConj (leviAut (1 : F ≃ₐ[F] F) B) a d = a⁻¹ * d * a := by
    rw [twistedConj_apply, ha]
  simp only [hx, twistedRelativeParabolicDiscriminant_one] at hmap
  set x := a⁻¹ * d * a
  have hfib (u : B.unipotentSubgroup F) :
      (u : GeneralLinear n F)⁻¹ * B.leviEmbedding F x * u =
        B.leviEmbedding F x *
          (twistedRadicalFibre (1 : F ≃ₐ[F] F) B x u : GeneralLinear n F) := by
    rw [coe_twistedRadicalFibre, entrywiseAut_one_apply]
    group
  have hcont : Continuous (twistedRadicalFibre (1 : F ≃ₐ[F] F) B x) :=
    continuous_twistedRadicalFibre _ B x
  have hgm : Measurable fun v : B.unipotentSubgroup F => g (B.leviEmbedding F x * v) :=
    hg.comp ((measurable_const_mul _).comp measurable_subtype_coe)
  simp_rw [hfib]
  rw [← lintegral_map hgm hcont.measurable, hmap, lintegral_smul_measure, ENNReal.smul_def,
    smul_eq_mul]

omit [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)] in
/-- `σ(y⁻¹ t y) ≤ 2 σ(y) + σ(t)`. -/
theorem matrixHeight_conj_le (y t : GeneralLinear n F) :
    matrixHeight F n (y⁻¹ * t * y) ≤ 2 * matrixHeight F n y + matrixHeight F n t := by
  have h1 := matrixHeight_mul_le (F := F) (y⁻¹ * t) y
  have h2 := matrixHeight_mul_le (F := F) y⁻¹ t
  have h3 : matrixHeight F n y⁻¹ = matrixHeight F n y := by
    rw [matrixHeight, matrixHeight, inv_inv, max_comm]
  linarith

/-- **Two-block descent of conjugation integrals.** Let `P = M U` be a standard block parabolic
of `GL_n(F)` with at most two blocks, `dg = dm du dk` the normalized Iwasawa decomposition,
and `ξ ≥ 0` continuous and invariant under conjugation by `GL_n(𝒪)`. Use lower Lebesgue
integrals in `ℝ≥0∞` and write Levi elements as matrices in expressions on `GL_n(F)`.
For `d, d', c ≥ 0` and any real-valued `Φ` on `M`, assume the constant-term estimate
`δ(x)^(1/2) ∫⁻ v, ENNReal.ofReal (ξ(x v) (1 + σ(x v))^(-d')) ∂μU ≤ ENNReal.ofReal (c Φ(x))`
for every `x ∈ M`. Then for `t ∈ M` with `D_rel(t) ≠ 0`,
`∫⁻ y, ENNReal.ofReal (ξ(y⁻¹ t y) (1 + σ(y))^(-(d + d'))) ∂μG ≤
  ENNReal.ofReal (2^d' (1 + σ(t))^d' c) |D_rel(t)|^(-1/2)
    ∫⁻ m, ENNReal.ofReal ((1 + σ(m))^(-d) Φ(m⁻¹ t m)) ∂μM`. -/
theorem lintegral_conj_leviEmbedding_le (hn : 0 < n) (hB : B.length ≤ 2)
    (μG : Measure (GeneralLinear n F)) [μG.IsHaarMeasure] (hG : μG (integralGL F n) = 1)
    [MeasurableSpace (B.Levi F)] [BorelSpace (B.Levi F)]
    (μM : Measure (B.Levi F)) [μM.IsHaarMeasure]
    (hM : μM {x | ∀ i, x i ∈ integralGL F (B.size i)} = 1)
    (ξ : GeneralLinear n F → ℝ) (hξc : Continuous ξ) (hξ0 : ∀ g, 0 ≤ ξ g)
    (hξK : ∀ k ∈ integralGL F n, ∀ g, ξ (k⁻¹ * g * k) = ξ g)
    {d d' c : ℝ} (hd : 0 ≤ d) (hd' : 0 ≤ d') (hc : 0 ≤ c)
    (Φ : B.Levi F → ℝ)
    (hC : ∀ x : B.Levi F, (NNReal.sqrt (δ x : ℝ≥0) : ℝ≥0∞) *
        ∫⁻ v : B.unipotentSubgroup F, ENNReal.ofReal (ξ (B.leviEmbedding F x * v) *
          (1 + matrixHeight F n (B.leviEmbedding F x * v)) ^ (-d'))
            ∂orbitalDescentRadicalHaar (E := F) B ≤ ENNReal.ofReal (c * Φ x))
    (t : B.Levi F) (hD : relativeParabolicDiscriminant B F t ≠ 0) :
    ∫⁻ y, ENNReal.ofReal (ξ (y⁻¹ * B.leviEmbedding F t * y) *
        (1 + matrixHeight F n y) ^ (-(d + d'))) ∂μG ≤
      ENNReal.ofReal (2 ^ d' * (1 + matrixHeight F n (B.leviEmbedding F t)) ^ d' * c) *
        (((NNReal.sqrt (residueAbsoluteNNReal F (relativeParabolicDiscriminant B F t)))⁻¹ :
          ℝ≥0) : ℝ≥0∞) *
        ∫⁻ m, ENNReal.ofReal ((1 + matrixHeight F n (B.leviEmbedding F m)) ^ (-d) *
          Φ (m⁻¹ * t * m)) ∂μM := by
  classical
  set t₀ := B.leviEmbedding F t with ht₀
  let μK : Measure (integralGL F n) := Measure.haarMeasure ⊤
  have : IsProbabilityMeasure μK := by
    refine ⟨?_⟩
    have h := Measure.haarMeasure_self
      (K₀ := (⊤ : TopologicalSpace.PositiveCompacts (integralGL F n)))
    rwa [TopologicalSpace.PositiveCompacts.coe_top] at h
  let μU := orbitalDescentRadicalHaar (E := F) B
  have hU : μU {y | (y : GeneralLinear n F) ∈ integralGL F n} = 1 :=
    orbitalDescentRadicalHaar_integral (E := F) B
  have hiw := TwistedVanDijk.iwasawa_measure_eq B μG μM μU μK hG hM hU
  have hσc := continuous_matrixHeight_of_pos (F := F) hn
  have hpos : ∀ y : GeneralLinear n F, 0 < 1 + matrixHeight F n y := fun y => by
    have := matrixHeight_nonneg (F := F) y
    positivity
  have hwc (r : ℝ) : Continuous fun y : GeneralLinear n F => (1 + matrixHeight F n y) ^ r :=
    (continuous_const.add hσc).rpow_const fun y => Or.inl (hpos y).ne'
  let f : GeneralLinear n F → ℝ≥0∞ := fun y =>
    ENNReal.ofReal (ξ (y⁻¹ * t₀ * y) * (1 + matrixHeight F n y) ^ (-(d + d')))
  have hfc : Continuous f := ENNReal.continuous_ofReal.comp
    ((hξc.comp ((continuous_inv.mul continuous_const).mul continuous_id)).mul (hwc _))
  let g : GeneralLinear n F → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (ξ z * (1 + matrixHeight F n z) ^ (-d'))
  have hgc : Continuous g := ENNReal.continuous_ofReal.comp (hξc.mul (hwc _))
  let φ : (B.Levi F × B.unipotentSubgroup F) × integralGL F n → GeneralLinear n F := fun x =>
    B.leviEmbedding F x.1.1 * (x.1.2 : GeneralLinear n F) * (x.2 : GeneralLinear n F)
  have hlev : Continuous fun m : B.Levi F => B.leviEmbedding F m :=
    (B.leviEmbeddingContinuous F).continuous
  have hφ : Continuous φ :=
    ((hlev.comp (continuous_fst.comp continuous_fst)).mul
      (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).mul
      (continuous_subtype_val.comp continuous_snd)
  have hψ : Continuous fun p : B.Levi F × B.unipotentSubgroup F =>
      B.leviEmbedding F p.1 * (p.2 : GeneralLinear n F) :=
    (hlev.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)
  -- Step 1: the Iwasawa decomposition, and the compact factor drops out.
  have hK (p : B.Levi F × B.unipotentSubgroup F) :
      ∫⁻ k, f (φ (p, k)) ∂μK = f (B.leviEmbedding F p.1 * p.2) := by
    have h (k : integralGL F n) : f (φ (p, k)) = f (B.leviEmbedding F p.1 * p.2) := by
      simp only [φ, f]
      rw [matrixHeight_mul_of_mem_integralGL _ k.property, mul_inv_rev,
        show (k : GeneralLinear n F)⁻¹ * (B.leviEmbedding F p.1 * (p.2 : GeneralLinear n F))⁻¹ *
            t₀ * (B.leviEmbedding F p.1 * (p.2 : GeneralLinear n F) * k) =
          (k : GeneralLinear n F)⁻¹ * ((B.leviEmbedding F p.1 * (p.2 : GeneralLinear n F))⁻¹ *
            t₀ * (B.leviEmbedding F p.1 * (p.2 : GeneralLinear n F))) * k by group,
        hξK _ k.property]
    simp_rw [h, lintegral_const, measure_univ, mul_one]
  have h1 : ∫⁻ y, f y ∂μG =
      ∫⁻ m, ∫⁻ u, f (B.leviEmbedding F m * (u : GeneralLinear n F)) ∂μU ∂μM := by
    rw [hiw, lintegral_map hfc.measurable hφ.measurable]
    rw [show ∫⁻ a, f (φ a) ∂((μM.prod μU).prod μK) =
        ∫⁻ p, ∫⁻ k, f (φ (p, k)) ∂μK ∂(μM.prod μU) from
      lintegral_prod _ (hfc.comp hφ).aemeasurable]
    simp_rw [hK]
    exact lintegral_prod (fun p : B.Levi F × B.unipotentSubgroup F =>
      f (B.leviEmbedding F p.1 * (p.2 : GeneralLinear n F))) (hfc.comp hψ).aemeasurable
  -- Step 2: the pointwise weight inequality.
  have h2 (m : B.Levi F) (u : B.unipotentSubgroup F) :
      f (B.leviEmbedding F m * (u : GeneralLinear n F)) ≤
        ENNReal.ofReal (2 ^ d' * (1 + matrixHeight F n t₀) ^ d') *
          ENNReal.ofReal ((1 + matrixHeight F n (B.leviEmbedding F m)) ^ (-d)) *
            g ((u : GeneralLinear n F)⁻¹ * B.leviEmbedding F (m⁻¹ * t * m) * u) := by
    set y := B.leviEmbedding F m * (u : GeneralLinear n F)
    have hw : (u : GeneralLinear n F)⁻¹ * B.leviEmbedding F (m⁻¹ * t * m) * u = y⁻¹ * t₀ * y := by
      simp only [y, ht₀, map_mul, map_inv]
      group
    rw [hw]
    simp only [f, g]
    have hX : 0 ≤ 2 ^ d' * (1 + matrixHeight F n t₀) ^ d' :=
      mul_nonneg (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg (hpos _).le _)
    have hW : 0 ≤ (1 + matrixHeight F n (B.leviEmbedding F m)) ^ (-d) :=
      Real.rpow_nonneg (hpos _).le _
    rw [← ENNReal.ofReal_mul hX, ← ENNReal.ofReal_mul (mul_nonneg hX hW)]
    apply ENNReal.ofReal_le_ofReal
    have hineq := one_add_rpow_neg_add_le (matrixHeight_nonneg (F := F) _)
      (matrixHeight_leviEmbedding_le_mul B m u.property) (matrixHeight_nonneg (F := F) t₀)
      (matrixHeight_nonneg (F := F) _) (matrixHeight_conj_le y t₀) hd hd'
    have hξy := hξ0 (y⁻¹ * t₀ * y)
    calc ξ (y⁻¹ * t₀ * y) * (1 + matrixHeight F n y) ^ (-(d + d'))
        ≤ ξ (y⁻¹ * t₀ * y) * (2 ^ d' * (1 + matrixHeight F n t₀) ^ d' *
            ((1 + matrixHeight F n (B.leviEmbedding F m)) ^ (-d) *
              (1 + matrixHeight F n (y⁻¹ * t₀ * y)) ^ (-d'))) :=
          mul_le_mul_of_nonneg_left hineq hξy
      _ = _ := by ring
  -- Step 3: the radical fibre and the constant-term estimate.
  set D := relativeParabolicDiscriminant B F t
  set s : ℝ≥0 := (NNReal.sqrt (residueAbsoluteNNReal F D))⁻¹
  have h3 (m : B.Levi F) :
      ∫⁻ u : B.unipotentSubgroup F,
          g ((u : GeneralLinear n F)⁻¹ * B.leviEmbedding F (m⁻¹ * t * m) * u) ∂μU ≤
        (s : ℝ≥0∞) * ENNReal.ofReal (c * Φ (m⁻¹ * t * m)) := by
    rw [lintegral_radical_conj_eq B hB m t hD g hgc.measurable, ENNReal.coe_mul, mul_assoc]
    gcongr
    exact hC _
  -- Step 4: assemble.
  rw [h1]
  calc ∫⁻ m, ∫⁻ u, f (B.leviEmbedding F m * (u : GeneralLinear n F)) ∂μU ∂μM
      ≤ ∫⁻ m, ENNReal.ofReal (2 ^ d' * (1 + matrixHeight F n t₀) ^ d') *
          ENNReal.ofReal ((1 + matrixHeight F n (B.leviEmbedding F m)) ^ (-d)) *
            ((s : ℝ≥0∞) * ENNReal.ofReal (c * Φ (m⁻¹ * t * m))) ∂μM := by
        refine lintegral_mono fun m => ?_
        calc ∫⁻ u, f (B.leviEmbedding F m * (u : GeneralLinear n F)) ∂μU
            ≤ ∫⁻ u, ENNReal.ofReal (2 ^ d' * (1 + matrixHeight F n t₀) ^ d') *
                ENNReal.ofReal ((1 + matrixHeight F n (B.leviEmbedding F m)) ^ (-d)) *
                  g ((u : GeneralLinear n F)⁻¹ * B.leviEmbedding F (m⁻¹ * t * m) * u) ∂μU :=
              lintegral_mono fun u => h2 m u
          _ = ENNReal.ofReal (2 ^ d' * (1 + matrixHeight F n t₀) ^ d') *
                ENNReal.ofReal ((1 + matrixHeight F n (B.leviEmbedding F m)) ^ (-d)) *
                  ∫⁻ u, g ((u : GeneralLinear n F)⁻¹ * B.leviEmbedding F (m⁻¹ * t * m) * u)
                    ∂μU := by
              rw [lintegral_const_mul]
              exact hgc.measurable.comp (((continuous_subtype_val.inv.mul continuous_const).mul
                continuous_subtype_val).measurable)
          _ ≤ _ := by gcongr; exact h3 m
    _ = ENNReal.ofReal (2 ^ d' * (1 + matrixHeight F n t₀) ^ d' * c) * (s : ℝ≥0∞) *
          ∫⁻ m, ENNReal.ofReal ((1 + matrixHeight F n (B.leviEmbedding F m)) ^ (-d) *
            Φ (m⁻¹ * t * m)) ∂μM := by
        rw [← lintegral_const_mul']
        · refine lintegral_congr fun m => ?_
          have h0 : 0 ≤ (1 + matrixHeight F n (B.leviEmbedding F m)) ^ (-d) :=
            (Real.rpow_pos_of_pos (hpos _) _).le
          have hX : 0 ≤ 2 ^ d' * (1 + matrixHeight F n t₀) ^ d' :=
            mul_nonneg (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg (hpos _).le _)
          rw [ENNReal.ofReal_mul hX, ENNReal.ofReal_mul h0, ENNReal.ofReal_mul hc]
          ring
        · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top

end Descent

end Langlands.BaseChange

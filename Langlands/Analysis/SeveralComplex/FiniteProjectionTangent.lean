import Langlands.Analysis.SeveralComplex.FiniteProjectionZariskiClosed
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-! # Tangent vectors of a set finite over affine space

Let `D : FiniteProjectionData ι κ` describe a closed set `Y ⊆ ℂ^ι` finite over `ℂ^κ` under the
polynomial projection `π = polyMap D.P`, satisfying the hypotheses of the Zariski closedness
criterion `FiniteProjectionData.mem_of_forall_eval_eq_zero`. Let `y₀ = u a₀` be a point of `Y`
near which `Y` is the image of an analytic map `u : ℂ^n → ℂ^ι` such that `π ∘ u` has an
invertible differential at `a₀`. Then every vector `v` killed by the differentials at `y₀` of
all polynomials vanishing on `Y` is tangent to `u`, that is, lies in the range of the
differential of `u` at `a₀`.

The polynomials used are those of the proof of the criterion:
`F(y) = ∑_k Q_k(π y) Λ(y)^k` for a linear form `Λ` separating `y₀` from the other points of its
fibre, where `∑_k Q_k(c) X^k = ∏_{y ∈ fibre c} (X - Λ(y))` off `δ = 0`. Because only one
sheet of `Y` passes through `y₀`, `Λ(y₀)` is a simple root of `∑_k Q_k(π y₀) X^k`, so the
differential of `F` at `y₀` is a nonzero multiple of `Λ` modulo the differential of `π`.

## Main results

- `FiniteProjectionData.exists_fderiv_eq_mul`: the polynomial `F` attached to a separating
  linear form `Λ`, and its differential on the kernel of the differential of `π`.
- `FiniteProjectionData.mem_range_fderiv_of_forall_fderiv_eq_zero`: the tangency statement.
-/

open Filter Topology Metric

namespace Langlands.Analysis.SeveralComplex

/-- The derivative of `∏_{x ∈ s} (X - f x)` at the root `f i` is `∏_{x ∈ s, x ≠ i} (f i - f x)`. -/
theorem eval_derivative_prod_X_sub_C {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℂ)
    {i : α} (hi : i ∈ s) :
    (Polynomial.derivative (∏ x ∈ s, (Polynomial.X - Polynomial.C (f x)))).eval (f i) =
      ∏ x ∈ s.erase i, (f i - f x) := by
  rw [← Finset.mul_prod_erase s _ hi, Polynomial.derivative_mul, Polynomial.derivative_sub,
    Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self,
    zero_mul, add_zero, Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

namespace FiniteProjectionData

variable (D : FiniteProjectionData ι κ)

/-- The derivative of `charPoly`, written through polynomials `Q k` that agree with its
coefficients off `δ = 0`. -/
theorem eval_derivative_charPoly {Λ : ι → ℂ} {Q : ℕ → MvPolynomial κ ℂ}
    (hQ : ∀ k c, MvPolynomial.eval c D.δ ≠ 0 → MvPolynomial.eval c (Q k) = (D.charPoly Λ c).coeff k)
    {c : κ → ℂ} (hc : MvPolynomial.eval c D.δ ≠ 0) (w : ℂ) :
    (Polynomial.derivative (D.charPoly Λ c)).eval w =
      ∑ k ∈ Finset.range (D.degreeBound + 1),
        MvPolynomial.eval c (Q k) * ((k : ℂ) * w ^ (k - 1)) := by
  conv_lhs => rw [(D.charPoly Λ c).as_sum_range'
    (D.degreeBound + 1) (Nat.lt_succ_of_le (D.natDegree_charPoly_le Λ c))]
  rw [Polynomial.derivative_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.derivative_monomial, Polynomial.eval_monomial, hQ k c hc]
  ring

/-- The polynomials `Q k` agreeing off `δ = 0` with the coefficients of `charPoly Λ`, under the
hypotheses of the Zariski closedness criterion. -/
theorem exists_coeff_charPoly_eq {n : ℕ} (hcard : Fintype.card κ ≤ n)
    (hloc : ∀ y ∈ D.Y, MvPolynomial.eval (polyMap D.P y) D.δ ≠ 0 →
      ∃ (u : (Fin n → ℂ) → ι → ℂ) (a : Fin n → ℂ), AnalyticAt ℂ u a ∧ u a = y ∧
        (∀ᶠ a' in 𝓝 a, u a' ∈ D.Y) ∧ Function.Injective (fderiv ℂ u a))
    (Λ : ι → ℂ) :
    ∃ Q : ℕ → MvPolynomial κ ℂ, ∀ k c, MvPolynomial.eval c D.δ ≠ 0 →
      MvPolynomial.eval c (Q k) = (D.charPoly Λ c).coeff k := by
  have hopen : ∀ c, MvPolynomial.eval c D.δ ≠ 0 → ∀ y ∈ D.fiber c, ∀ U ∈ 𝓝 y,
      polyMap D.P '' (U ∩ D.Y) ∈ 𝓝 c := by
    rintro c hc y ⟨hy, rfl⟩ U hU
    obtain ⟨u, a, hu, hua, huY, hinj⟩ := hloc y hy hc
    exact D.image_mem_nhds_of_param hcard hy hc hu hua huY hinj hU
  obtain ⟨Cb, d, hb⟩ := D.exists_norm_coeff_charPoly_le Λ
  have hQ : ∀ k, ∃ q : MvPolynomial κ ℂ, ∀ c', MvPolynomial.eval c' D.δ ≠ 0 →
      MvPolynomial.eval c' q = (D.charPoly Λ c').coeff k := fun k =>
    exists_mvPolynomial_eq_of_analyticAt_of_growth D.δ_ne_zero
      (fun c' hc' => D.analyticAt_coeff_charPoly Λ hc' (hopen c' hc') k) (fun c' _ => hb c' k)
  choose Q hQ using hQ
  exact ⟨Q, fun k c hc => hQ k c hc⟩

/-- **The polynomial attached to a separating linear form.** Let `y₀ ∈ Y` have a neighbourhood
`V` on which `π` is injective on `Y`, and let `Λ` separate `y₀` from the other points of its
fibre. Under the hypotheses of the Zariski closedness criterion there are a polynomial `F`
vanishing on `Y` and `a ≠ 0` such that `dF(y₀) v = a · Λ(v)` whenever `dπ(y₀) v = 0`. -/
theorem exists_fderiv_eq_mul {n : ℕ} (hcard : Fintype.card κ ≤ n)
    (hdense : ∀ y ∈ D.Y,
      y ∈ closure {y' | y' ∈ D.Y ∧ MvPolynomial.eval (polyMap D.P y') D.δ ≠ 0})
    (hloc : ∀ y ∈ D.Y, MvPolynomial.eval (polyMap D.P y) D.δ ≠ 0 →
      ∃ (u : (Fin n → ℂ) → ι → ℂ) (a : Fin n → ℂ), AnalyticAt ℂ u a ∧ u a = y ∧
        (∀ᶠ a' in 𝓝 a, u a' ∈ D.Y) ∧ Function.Injective (fderiv ℂ u a))
    {y₀ : ι → ℂ} (hy₀ : y₀ ∈ D.Y) {V : Set (ι → ℂ)} (hV : V ∈ 𝓝 y₀)
    (hinj : Set.InjOn (polyMap D.P) (V ∩ D.Y)) (Λ : ι → ℂ)
    (hΛ : ∀ y ∈ D.fiber (polyMap D.P y₀), y ≠ y₀ → ∑ j, Λ j * y j ≠ ∑ j, Λ j * y₀ j) :
    ∃ F : MvPolynomial ι ℂ, (∀ y ∈ D.Y, MvPolynomial.eval y F = 0) ∧ ∃ a : ℂ, a ≠ 0 ∧
      ∀ v, fderiv ℂ (polyMap D.P) y₀ v = 0 →
        fderiv ℂ (fun y => MvPolynomial.eval y F) y₀ v = a * ∑ j, Λ j * v j := by
  classical
  obtain ⟨Q, hQ⟩ := D.exists_coeff_charPoly_eq hcard hloc Λ
  set E := D.degreeBound with hE_def
  set c₀ := polyMap D.P y₀ with hc₀_def
  have hgood : ∀ c', MvPolynomial.eval c' D.δ ≠ 0 → ∀ w', (D.charPoly Λ c').eval w' =
      ∑ k ∈ Finset.range (E + 1), MvPolynomial.eval c' (Q k) * w' ^ k := by
    intro c' hc' w'
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (D.natDegree_charPoly_le Λ c'))]
    exact Finset.sum_congr rfl fun k _ => by rw [hQ k c' hc']
  let F : MvPolynomial ι ℂ := ∑ k ∈ Finset.range (E + 1),
    MvPolynomial.bind₁ D.P (Q k) * (∑ j, MvPolynomial.C (Λ j) * MvPolynomial.X j) ^ k
  have hbind : ∀ (y : ι → ℂ) (q : MvPolynomial κ ℂ),
      MvPolynomial.eval y (MvPolynomial.bind₁ D.P q) = MvPolynomial.eval (polyMap D.P y) q :=
    fun y q => MvPolynomial.aeval_bind₁ y D.P q
  have hF : ∀ y, MvPolynomial.eval y F = ∑ k ∈ Finset.range (E + 1),
      MvPolynomial.eval (polyMap D.P y) (Q k) * (∑ j, Λ j * y j) ^ k := by
    intro y
    simp only [F, map_sum, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X, hbind]
  have hFY : ∀ y ∈ D.Y, MvPolynomial.eval y F = 0 := by
    have hclosed : IsClosed {y : ι → ℂ | MvPolynomial.eval y F = 0} :=
      isClosed_eq (MvPolynomial.continuous_eval F) continuous_const
    intro y hy
    refine closure_minimal ?_ hclosed (hdense y hy)
    rintro y' ⟨hy'Y, hy'δ⟩
    change MvPolynomial.eval y' F = 0
    rw [hF, ← hgood _ hy'δ]
    exact D.eval_charPoly_self Λ hy'Y
  -- the derivative in `X` of `∑_k Q_k(π y) X^k` at `Λ(y)`
  let lin : (ι → ℂ) → ℂ := fun y => ∑ j, Λ j * y j
  have hlin : Continuous lin := continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)
  let ψ : (ι → ℂ) → ℂ := fun y => ∑ k ∈ Finset.range (E + 1),
    MvPolynomial.eval (polyMap D.P y) (Q k) * ((k : ℂ) * lin y ^ (k - 1))
  have hψ : Continuous ψ := continuous_finsetSum _ fun k _ =>
    ((MvPolynomial.continuous_eval _).comp (continuous_polyMap D.P)).mul
      (continuous_const.mul (hlin.pow _))
  -- `Λ(y₀)` is a simple root
  have hψ0 : ψ y₀ ≠ 0 := by
    intro hzero
    have hVi : y₀ ∈ interior V := mem_interior_iff_mem_nhds.mpr hV
    set K := {y | y ∈ D.Y ∧ polyMap D.P y ∈ closedBall c₀ 1} ∩ (interior V)ᶜ
    have hK : IsCompact K :=
      (D.isCompact_preimage (isCompact_closedBall c₀ 1)).inter_right
        isOpen_interior.isClosed_compl
    let h : (ι → ℂ) → (κ → ℂ) × ℂ := fun y => (polyMap D.P y, lin y)
    have hh : Continuous h := (continuous_polyMap D.P).prodMk hlin
    have hL : IsClosed (h '' K) := (hK.image hh).isClosed
    have hnot : (c₀, lin y₀) ∉ h '' K := by
      rintro ⟨y, ⟨⟨hyY, -⟩, hyV⟩, hy⟩
      simp only [h, Prod.mk.injEq] at hy
      by_cases hyy : y = y₀
      · exact hyV (hyy ▸ hVi)
      · exact hΛ y ⟨hyY, hy.1⟩ hyy hy.2
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hL.isOpen_compl (c₀, lin y₀) hnot
    set η := min ε 1 with hη_def
    have hη : 0 < η := lt_min hε one_pos
    have hfar : ∀ y ∈ K, dist (polyMap D.P y) c₀ < η → η ≤ ‖lin y - lin y₀‖ := by
      intro y hyK hyc
      by_contra hlt
      push Not at hlt
      refine hball ?_ ⟨y, hyK, rfl⟩
      rw [mem_ball, Prod.dist_eq, max_lt_iff]
      refine ⟨hyc.trans_le (min_le_left _ _), ?_⟩
      rw [dist_eq_norm]
      exact hlt.trans_le (min_le_left _ _)
    -- points near `y₀`
    obtain ⟨ρ, hρ, hρψ⟩ := Metric.continuousAt_iff.mp hψ.continuousAt ((η / 2) ^ E)
      (by positivity)
    obtain ⟨ρ₁, hρ₁, hρ₁π⟩ := Metric.continuousAt_iff.mp (continuous_polyMap D.P).continuousAt
      η hη
    obtain ⟨ρ₂, hρ₂, hρ₂l⟩ := Metric.continuousAt_iff.mp hlin.continuousAt (η / 2)
      (by positivity)
    obtain ⟨ρ₃, hρ₃, hρ₃V⟩ := Metric.mem_nhds_iff.mp hV
    obtain ⟨y', ⟨hy'Y, hy'δ⟩, hy'd⟩ := Metric.mem_closure_iff.mp (hdense y₀ hy₀)
      (min (min ρ ρ₁) (min ρ₂ ρ₃)) (by positivity)
    rw [dist_comm] at hy'd
    simp only [lt_min_iff] at hy'd
    obtain ⟨⟨hd, hd₁⟩, hd₂, hd₃⟩ := hy'd
    have hsmall : ‖ψ y'‖ < (η / 2) ^ E := by
      have := hρψ hd
      rwa [hzero, dist_zero_right] at this
    set c' := polyMap D.P y' with hc'_def
    have hy'V : y' ∈ V := hρ₃V (mem_ball.mpr hd₃)
    have hc'c : dist c' c₀ < η := hρ₁π hd₁
    have hl' : ‖lin y' - lin y₀‖ < η / 2 := by
      have := hρ₂l hd₂
      rwa [dist_eq_norm] at this
    have hmem : y' ∈ (D.fiber_finite c').toFinset :=
      (D.fiber_finite c').mem_toFinset.mpr ⟨hy'Y, rfl⟩
    have hψ' : ψ y' = ∏ y ∈ (D.fiber_finite c').toFinset.erase y', (lin y' - lin y) := by
      have h1 := D.eval_derivative_charPoly (fun k c hc => hQ k c hc) hy'δ (lin y')
      rw [← eval_derivative_prod_X_sub_C _ lin hmem]
      exact h1.symm
    have hlarge : (η / 2) ^ E ≤ ‖ψ y'‖ := by
      rw [hψ', norm_prod]
      have hcard' : ((D.fiber_finite c').toFinset.erase y').card ≤ E :=
        (Finset.card_erase_le).trans (D.card_fiber_le c')
      calc (η / 2) ^ E ≤ (η / 2) ^ ((D.fiber_finite c').toFinset.erase y').card :=
            pow_le_pow_of_le_one (by positivity)
              (by linarith [min_le_right ε 1]) hcard'
        _ = ∏ _y ∈ (D.fiber_finite c').toFinset.erase y', η / 2 := (Finset.prod_const _).symm
        _ ≤ _ := by
          refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun y hy => ?_
          obtain ⟨hyy', hyfs⟩ := Finset.mem_erase.mp hy
          obtain ⟨hyY, hyc⟩ := (D.fiber_finite c').mem_toFinset.mp hyfs
          have hyV : y ∉ V := fun hyV => hyy' (hinj ⟨hyV, hyY⟩ ⟨hy'V, hy'Y⟩ hyc)
          have hyK : y ∈ K :=
            ⟨⟨hyY, by rw [hyc]; exact mem_closedBall.mpr (hc'c.le.trans (min_le_right _ _))⟩,
              fun hyi => hyV (interior_subset hyi)⟩
          have h2 := hfar y hyK (by rw [hyc]; exact hc'c)
          have h3 : ‖lin y - lin y₀‖ ≤ ‖lin y' - lin y‖ + ‖lin y' - lin y₀‖ := by
            calc ‖lin y - lin y₀‖ = ‖-(lin y' - lin y) + (lin y' - lin y₀)‖ := by ring_nf
              _ ≤ ‖-(lin y' - lin y)‖ + ‖lin y' - lin y₀‖ := norm_add_le _ _
              _ = _ := by rw [norm_neg]
          linarith
    linarith
  refine ⟨F, hFY, ψ y₀, hψ0, fun v hv => ?_⟩
  -- the differential of `F`
  have hΛd : HasFDerivAt lin (∑ j, Λ j • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) j)
      y₀ := by
    have : lin = ⇑(∑ j, Λ j • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) j) := by
      funext y
      simp [lin]
    rw [this]
    exact ContinuousLinearMap.hasFDerivAt _
  have hπd : DifferentiableAt ℂ (polyMap D.P) y₀ := (analyticAt_polyMap D.P y₀).differentiableAt
  have hQd : ∀ k, DifferentiableAt ℂ (fun c => MvPolynomial.eval c (Q k)) c₀ := fun k =>
    (AnalyticOnNhd.eval_mvPolynomial (Q k) c₀ trivial).differentiableAt
  have hGd : ∀ k, HasFDerivAt (fun y => MvPolynomial.eval (polyMap D.P y) (Q k))
      ((fderiv ℂ (fun c => MvPolynomial.eval c (Q k)) c₀).comp (fderiv ℂ (polyMap D.P) y₀)) y₀ :=
    fun k => HasFDerivAt.comp (g := fun c => MvPolynomial.eval c (Q k)) y₀ (hQd k).hasFDerivAt
      hπd.hasFDerivAt
  have hsum := HasFDerivAt.fun_sum (u := Finset.range (E + 1))
    fun k _ => (hGd k).mul (hΛd.pow k)
  have hFeq : (fun y => MvPolynomial.eval y F) = fun y => ∑ k ∈ Finset.range (E + 1),
      MvPolynomial.eval (polyMap D.P y) (Q k) * lin y ^ k := funext hF
  rw [hFeq, show fderiv ℂ (fun y => ∑ k ∈ Finset.range (E + 1),
      MvPolynomial.eval (polyMap D.P y) (Q k) * lin y ^ k) y₀ = _ from hsum.fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, hv, map_zero, smul_eq_mul, ψ, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [lin]
  ring

/-- **Tangent vectors.** Let `y₀ = u a₀ ∈ Y`, where `u : ℂ^n → ℂ^ι` is analytic at `a₀` and maps
a neighbourhood of `a₀` into `Y`, every neighbourhood of `a₀` maps onto a neighbourhood of `y₀`
in `Y`, and `π ∘ u` has a bijective differential at `a₀`. Under the hypotheses of the Zariski
closedness criterion, a vector `v` with `dF(y₀) v = 0` for every polynomial `F` vanishing on `Y`
lies in the range of the differential of `u` at `a₀`. -/
theorem mem_range_fderiv_of_forall_fderiv_eq_zero {n : ℕ} (hcard : Fintype.card κ ≤ n)
    (hdense : ∀ y ∈ D.Y,
      y ∈ closure {y' | y' ∈ D.Y ∧ MvPolynomial.eval (polyMap D.P y') D.δ ≠ 0})
    (hloc : ∀ y ∈ D.Y, MvPolynomial.eval (polyMap D.P y) D.δ ≠ 0 →
      ∃ (u : (Fin n → ℂ) → ι → ℂ) (a : Fin n → ℂ), AnalyticAt ℂ u a ∧ u a = y ∧
        (∀ᶠ a' in 𝓝 a, u a' ∈ D.Y) ∧ Function.Injective (fderiv ℂ u a))
    {u : (Fin n → ℂ) → ι → ℂ} {a₀ : Fin n → ℂ} (hu : AnalyticAt ℂ u a₀)
    (huY : ∀ᶠ a in 𝓝 a₀, u a ∈ D.Y)
    (hcover : ∀ U ∈ 𝓝 a₀, ∃ V ∈ 𝓝 (u a₀), V ∩ D.Y ⊆ u '' U)
    (hbij : Function.Bijective (fderiv ℂ (fun a => polyMap D.P (u a)) a₀)) {v : ι → ℂ}
    (hv : ∀ F : MvPolynomial ι ℂ, (∀ y ∈ D.Y, MvPolynomial.eval y F = 0) →
      fderiv ℂ (fun y => MvPolynomial.eval y F) (u a₀) v = 0) :
    v ∈ LinearMap.range (fderiv ℂ u a₀ : (Fin n → ℂ) →ₗ[ℂ] ι → ℂ) := by
  classical
  set y₀ := u a₀ with hy₀_def
  set c₀ := polyMap D.P y₀ with hc₀_def
  set g : (Fin n → ℂ) → κ → ℂ := fun a => polyMap D.P (u a) with hg_def
  have hy₀ : y₀ ∈ D.Y := huY.self_of_nhds
  have hga : AnalyticAt ℂ g a₀ := (analyticAt_polyMap D.P _).comp hu
  -- local injectivity of `π` on `Y` near `y₀`
  let e : (Fin n → ℂ) ≃L[ℂ] (κ → ℂ) :=
    (LinearEquiv.ofBijective (fderiv ℂ g a₀ : (Fin n → ℂ) →ₗ[ℂ] κ → ℂ) hbij).toContinuousLinearEquiv
  have hstrict : HasStrictFDerivAt g (e : (Fin n → ℂ) →L[ℂ] κ → ℂ) a₀ := by
    have he : (e : (Fin n → ℂ) →L[ℂ] κ → ℂ) = fderiv ℂ g a₀ := by
      ext w
      rfl
    rw [he]
    exact hga.hasStrictFDerivAt
  set Φ := hstrict.toOpenPartialHomeomorph g
  have hU₀ : Φ.source ∈ 𝓝 a₀ := Φ.open_source.mem_nhds hstrict.mem_toOpenPartialHomeomorph_source
  obtain ⟨V, hV, hVY⟩ := hcover _ (Filter.inter_mem hU₀ huY)
  have hinj : Set.InjOn (polyMap D.P) (V ∩ D.Y) := by
    intro y hy y' hy' hyy'
    obtain ⟨a, ⟨ha, -⟩, rfl⟩ := hVY hy
    obtain ⟨a', ⟨ha', -⟩, rfl⟩ := hVY hy'
    have : a = a' := Φ.injOn ha ha' (by simpa [Φ] using hyy')
    rw [this]
  -- reduce to a vector in the kernel of `dπ(y₀)`
  have hπd : DifferentiableAt ℂ (polyMap D.P) y₀ := (analyticAt_polyMap D.P y₀).differentiableAt
  have hchain : fderiv ℂ g a₀ = (fderiv ℂ (polyMap D.P) y₀).comp (fderiv ℂ u a₀) :=
    fderiv_comp a₀ hπd hu.differentiableAt
  obtain ⟨w, hw⟩ := hbij.2 (fderiv ℂ (polyMap D.P) y₀ v)
  set v' := v - fderiv ℂ u a₀ w with hv'_def
  have hv'π : fderiv ℂ (polyMap D.P) y₀ v' = 0 := by
    rw [hv'_def, map_sub, ← ContinuousLinearMap.comp_apply, ← hchain, hw, sub_self]
  have hv'F : ∀ F : MvPolynomial ι ℂ, (∀ y ∈ D.Y, MvPolynomial.eval y F = 0) →
      fderiv ℂ (fun y => MvPolynomial.eval y F) y₀ v' = 0 := by
    intro F hF
    have hFd : DifferentiableAt ℂ (fun y => MvPolynomial.eval y F) y₀ :=
      (AnalyticOnNhd.eval_mvPolynomial F y₀ trivial).differentiableAt
    have hcomp : (fun a => MvPolynomial.eval (u a) F) =ᶠ[𝓝 a₀] fun _ => 0 := by
      filter_upwards [huY] with a ha
      exact hF _ ha
    have h0 : (fderiv ℂ (fun y => MvPolynomial.eval y F) y₀).comp (fderiv ℂ u a₀) = 0 := by
      rw [← fderiv_comp a₀ hFd hu.differentiableAt]
      exact (hcomp.fderiv_eq).trans (fderiv_const_apply 0)
    have h1 := congrArg (fun L => L w) h0
    simp only [ContinuousLinearMap.comp_apply, zero_apply] at h1
    rw [hv'_def, map_sub, h1, sub_zero]
    exact hv F hF
  -- separating linear forms kill `v'`
  have hsep : ∀ Λ : ι → ℂ, (∀ y ∈ D.fiber c₀, y ≠ y₀ → ∑ j, Λ j * y j ≠ ∑ j, Λ j * y₀ j) →
      ∑ j, Λ j * v' j = 0 := by
    intro Λ hΛ
    obtain ⟨F, hFY, a, ha, hFd⟩ := D.exists_fderiv_eq_mul hcard hdense hloc hy₀ hV hinj Λ hΛ
    have := hFd v' hv'π
    rw [hv'F F hFY] at this
    exact (mul_eq_zero.mp this.symm).resolve_left ha
  obtain ⟨Λ₀, hΛ₀⟩ := exists_linear_separating (D.fiber_finite c₀).toFinset y₀
  have hΛ₀' : ∀ y ∈ D.fiber c₀, y ≠ y₀ → ∑ j, Λ₀ j * y j ≠ ∑ j, Λ₀ j * y₀ j :=
    fun y hy => hΛ₀ y ((D.fiber_finite c₀).mem_toFinset.mpr hy)
  have hv'0 : v' = 0 := by
    funext i
    -- perturb `Λ₀` in the direction of the `i`-th coordinate
    set B := (D.fiber_finite c₀).toFinset.image
      (fun y => (∑ j, Λ₀ j * y₀ j - ∑ j, Λ₀ j * y j) / (y i - y₀ i)) with hB_def
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset (insert 0 B)
    rw [Finset.mem_insert, not_or] at ht
    obtain ⟨ht0, htB⟩ := ht
    set Λt : ι → ℂ := Λ₀ + Pi.single i t with hΛt_def
    have hlin : ∀ z : ι → ℂ, ∑ j, Λt j * z j = ∑ j, Λ₀ j * z j + t * z i := by
      intro z
      simp [Λt, add_mul, Finset.sum_add_distrib, Pi.single_apply]
    have hsept : ∀ y ∈ D.fiber c₀, y ≠ y₀ →
        ∑ j, Λt j * y j ≠ ∑ j, Λt j * y₀ j := by
      intro y hy hne heq
      rw [hlin, hlin] at heq
      by_cases hyi : y i = y₀ i
      · rw [hyi] at heq
        exact hΛ₀' y hy hne (add_right_cancel heq)
      · apply htB
        refine Finset.mem_image.mpr ⟨y, (D.fiber_finite c₀).mem_toFinset.mpr hy, ?_⟩
        have hsub : y i - y₀ i ≠ 0 := sub_ne_zero.mpr hyi
        rw [div_eq_iff hsub]
        linear_combination -heq
    have h1 := hsep _ hsept
    rw [hlin, hsep Λ₀ hΛ₀', zero_add] at h1
    exact (mul_eq_zero.mp h1).resolve_left ht0
  refine ⟨w, ?_⟩
  have : v = fderiv ℂ u a₀ w := by
    rw [← sub_eq_zero]
    exact hv'0
  exact this.symm

end FiniteProjectionData

end Langlands.Analysis.SeveralComplex

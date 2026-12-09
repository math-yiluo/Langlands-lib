import Langlands.Analysis.ConvergentPowerSeries.Descent

/-!
# Composition of convergent power series with analytic maps

For a map `Φ : ℂ^τ → ℂ^σ` that is analytic at the origin and fixes it, `analyticComp Φ F` is the
convergent power series of `z ↦ F (Φ z)`, obtained from the Taylor expansion of this analytic
function at the origin. It is additive and multiplicative, hence gives a ring homomorphism
between rings of convergent power series. For a polynomial map it sends polynomials to their
composites with the map.

We also record the evaluation of renamed series and the vanishing of the elements of an extended
polynomial ideal on the zero set of the ideal near the origin.
-/

open scoped ENNReal NNReal Topology
open MvPowerSeries Filter

namespace Langlands.Analysis.ConvergentPowerSeries

variable {σ τ : Type*} [Fintype σ] [Fintype τ]

/-! ### Evaluation of renamed series -/

theorem monomialValue_embDomain (y : τ → ℂ) (e : σ ↪ τ) (d : σ →₀ ℕ) :
    monomialValue y (Finsupp.embDomain e d) = monomialValue (y ∘ e) d := by
  rw [monomialValue_eq_prod, monomialValue_eq_prod, Finsupp.prod_embDomain]
  rfl

theorem eval_rename (e : σ ↪ τ) (F : MvPowerSeries σ ℂ) (y : τ → ℂ) :
    eval (rename e F) y = eval F (y ∘ e) := by
  unfold eval
  have hsupp : Function.support (fun x : τ →₀ ℕ =>
      coeff x (rename e F) * monomialValue y x) ⊆ Set.range (Finsupp.embDomain e) := by
    intro x hx
    by_contra hx'
    apply hx
    have h0 : coeff x (rename e F) = 0 := by
      refine coeff_rename_eq_zero _ _ fun ⟨z, hz⟩ => hx' ⟨z, ?_⟩
      rw [Finsupp.embDomain_eq_mapDomain]
      exact hz
    simp [h0]
  rw [← (Finsupp.embDomain_injective e).tsum_eq hsupp]
  simp only [coeff_embDomain_rename, monomialValue_embDomain]

/-! ### Composition with analytic maps -/

theorem IsConvergent.analyticAt_comp_of_eq {F : MvPowerSeries σ ℂ} (hF : IsConvergent F)
    {Φ : (τ → ℂ) → σ → ℂ} (hΦ : AnalyticAt ℂ Φ 0) (hΦ0 : Φ 0 = 0) :
    AnalyticAt ℂ (eval F ∘ Φ) 0 :=
  hF.analyticAt.comp_of_eq hΦ hΦ0

open Classical in
/-- The convergent power series of `z ↦ F (Φ z)` for a map `Φ` analytic at the origin with
`Φ 0 = 0`; it is `0` if these hypotheses fail or `F` is not convergent. -/
noncomputable def analyticComp (Φ : (τ → ℂ) → σ → ℂ) (F : MvPowerSeries σ ℂ) :
    MvPowerSeries τ ℂ :=
  if h : AnalyticAt ℂ Φ 0 ∧ Φ 0 = 0 ∧ IsConvergent F then
    (exists_isConvergent_of_analyticAt (h.2.2.analyticAt_comp_of_eq h.1 h.2.1)).choose
  else 0

theorem isConvergent_analyticComp (Φ : (τ → ℂ) → σ → ℂ) (F : MvPowerSeries σ ℂ) :
    IsConvergent (analyticComp Φ F) := by
  unfold analyticComp
  split_ifs with h
  · exact (exists_isConvergent_of_analyticAt (h.2.2.analyticAt_comp_of_eq h.1 h.2.1)).choose_spec.1
  · exact isConvergent_zero

variable {Φ : (τ → ℂ) → σ → ℂ}

theorem eval_analyticComp_eventuallyEq (hΦ : AnalyticAt ℂ Φ 0) (hΦ0 : Φ 0 = 0)
    {F : MvPowerSeries σ ℂ} (hF : IsConvergent F) :
    ∀ᶠ z in 𝓝 0, eval (analyticComp Φ F) z = eval F (Φ z) := by
  have h := (exists_isConvergent_of_analyticAt (hF.analyticAt_comp_of_eq hΦ hΦ0)).choose_spec.2
  unfold analyticComp
  rw [dite_eq_left ⟨hΦ, hΦ0, hF⟩]
  simpa using h

theorem tendsto_of_analyticAt (hΦ : AnalyticAt ℂ Φ 0) (hΦ0 : Φ 0 = 0) :
    Tendsto Φ (𝓝 0) (𝓝 0) := by
  have := hΦ.continuousAt.tendsto
  rwa [hΦ0] at this

theorem analyticComp_add (hΦ : AnalyticAt ℂ Φ 0) (hΦ0 : Φ 0 = 0) {F G : MvPowerSeries σ ℂ}
    (hF : IsConvergent F) (hG : IsConvergent G) :
    analyticComp Φ (F + G) = analyticComp Φ F + analyticComp Φ G := by
  refine (isConvergent_analyticComp Φ _).eq_of_eval_eventuallyEq
    ((isConvergent_analyticComp Φ F).add (isConvergent_analyticComp Φ G)) ?_
  filter_upwards [eval_analyticComp_eventuallyEq hΦ hΦ0 (hF.add hG),
    (isConvergent_analyticComp Φ F).eval_add_eventuallyEq (isConvergent_analyticComp Φ G),
    eval_analyticComp_eventuallyEq hΦ hΦ0 hF, eval_analyticComp_eventuallyEq hΦ hΦ0 hG,
    (tendsto_of_analyticAt hΦ hΦ0).eventually (hF.eval_add_eventuallyEq hG)]
    with z h1 h2 h3 h4 h5
  rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply]

theorem analyticComp_mul (hΦ : AnalyticAt ℂ Φ 0) (hΦ0 : Φ 0 = 0) {F G : MvPowerSeries σ ℂ}
    (hF : IsConvergent F) (hG : IsConvergent G) :
    analyticComp Φ (F * G) = analyticComp Φ F * analyticComp Φ G := by
  refine (isConvergent_analyticComp Φ _).eq_of_eval_eventuallyEq
    ((isConvergent_analyticComp Φ F).mul (isConvergent_analyticComp Φ G)) ?_
  filter_upwards [eval_analyticComp_eventuallyEq hΦ hΦ0 (hF.mul hG),
    (isConvergent_analyticComp Φ F).eval_mul_eventuallyEq (isConvergent_analyticComp Φ G),
    eval_analyticComp_eventuallyEq hΦ hΦ0 hF, eval_analyticComp_eventuallyEq hΦ hΦ0 hG,
    (tendsto_of_analyticAt hΦ hΦ0).eventually (hF.eval_mul_eventuallyEq hG)]
    with z h1 h2 h3 h4 h5
  rw [h1, h2, Pi.mul_apply, h3, h4, h5, Pi.mul_apply]

/-- If `F` is convergent and `eval F ∘ Φ` agrees near the origin with the evaluation of a
convergent `H`, then `analyticComp Φ F = H`. -/
theorem analyticComp_eq_of_eval (hΦ : AnalyticAt ℂ Φ 0) (hΦ0 : Φ 0 = 0)
    {F : MvPowerSeries σ ℂ} (hF : IsConvergent F) {H : MvPowerSeries τ ℂ} (hH : IsConvergent H)
    (h : ∀ᶠ z in 𝓝 0, eval H z = eval F (Φ z)) : analyticComp Φ F = H := by
  refine (isConvergent_analyticComp Φ _).eq_of_eval_eventuallyEq hH ?_
  filter_upwards [eval_analyticComp_eventuallyEq hΦ hΦ0 hF, h] with z h1 h2
  rw [h1, h2]

/-- Composition with `Φ` as a ring homomorphism between rings of convergent power series. -/
noncomputable def analyticCompHom (hΦ : AnalyticAt ℂ Φ 0) (hΦ0 : Φ 0 = 0) :
    convergentSubalgebra σ →+* convergentSubalgebra τ where
  toFun F := ⟨analyticComp Φ F, isConvergent_analyticComp Φ F⟩
  map_one' := Subtype.ext (by
    have h1 : IsConvergent (1 : MvPowerSeries σ ℂ) := by simpa using isConvergent_C (σ := σ) 1
    have h1' : IsConvergent (1 : MvPowerSeries τ ℂ) := by simpa using isConvergent_C (σ := τ) 1
    refine analyticComp_eq_of_eval hΦ hΦ0 h1 h1' (Eventually.of_forall fun z => ?_)
    simp only [OneMemClass.coe_one, eval_one])
  map_mul' F G := Subtype.ext
    (analyticComp_mul hΦ hΦ0 (mem_convergentSubalgebra.mp F.2) (mem_convergentSubalgebra.mp G.2))
  map_zero' := Subtype.ext (by
    refine analyticComp_eq_of_eval hΦ hΦ0 isConvergent_zero isConvergent_zero
      (Eventually.of_forall fun z => ?_)
    simp only [ZeroMemClass.coe_zero, eval_zero])
  map_add' F G := Subtype.ext
    (analyticComp_add hΦ hΦ0 (mem_convergentSubalgebra.mp F.2) (mem_convergentSubalgebra.mp G.2))

@[simp]
theorem coe_analyticCompHom (hΦ : AnalyticAt ℂ Φ 0) (hΦ0 : Φ 0 = 0)
    (F : convergentSubalgebra σ) :
    (analyticCompHom hΦ hΦ0 F : MvPowerSeries τ ℂ) = analyticComp Φ F :=
  rfl

/-! ### Polynomial maps -/

/-- The polynomial map with components `q i`. -/
noncomputable def polyComp (q : σ → MvPolynomial τ ℂ) (z : τ → ℂ) : σ → ℂ :=
  fun i => MvPolynomial.eval z (q i)

theorem analyticAt_polyComp (q : σ → MvPolynomial τ ℂ) (z : τ → ℂ) :
    AnalyticAt ℂ (polyComp q) z :=
  analyticAt_pi_iff.mpr fun i => AnalyticOnNhd.eval_mvPolynomial (q i) z trivial

omit [Fintype σ] [Fintype τ] in
theorem eval_aeval_eq (q : σ → MvPolynomial τ ℂ) (p : MvPolynomial σ ℂ) (z : τ → ℂ) :
    MvPolynomial.eval z (MvPolynomial.aeval q p) = MvPolynomial.eval (polyComp q z) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p r hp hr => rw [map_add, map_add, map_add, hp, hr]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.eval_X]
    rfl

/-- Composition of a polynomial with a polynomial map fixing the origin. -/
theorem analyticComp_coe (q : σ → MvPolynomial τ ℂ) (hq : polyComp q 0 = 0)
    (p : MvPolynomial σ ℂ) :
    analyticComp (polyComp q) (p : MvPowerSeries σ ℂ) =
      ((MvPolynomial.aeval q p : MvPolynomial τ ℂ) : MvPowerSeries τ ℂ) := by
  refine analyticComp_eq_of_eval (analyticAt_polyComp q 0) hq (isConvergent_coe p)
    (isConvergent_coe _) (Eventually.of_forall fun z => ?_)
  rw [eval_coe, eval_coe, eval_aeval_eq]

theorem analyticCompHom_polynomialToConvergent (q : σ → MvPolynomial τ ℂ)
    (hq : polyComp q 0 = 0) (p : MvPolynomial σ ℂ) :
    analyticCompHom (analyticAt_polyComp q 0) hq (polynomialToConvergent p) =
      polynomialToConvergent (MvPolynomial.aeval q p) :=
  Subtype.ext (by
    rw [coe_analyticCompHom, coe_polynomialToConvergent, coe_polynomialToConvergent,
      analyticComp_coe q hq])

/-- The image of an extended ideal under composition with a polynomial map. -/
theorem map_analyticCompHom_le (q : σ → MvPolynomial τ ℂ) (hq : polyComp q 0 = 0)
    (J : Ideal (MvPolynomial σ ℂ)) (J' : Ideal (MvPolynomial τ ℂ))
    (hJ : ∀ f ∈ J, MvPolynomial.aeval q f ∈ J') :
    (J.map (polynomialToConvergent (σ := σ))).map (analyticCompHom (analyticAt_polyComp q 0) hq)
      ≤ J'.map (polynomialToConvergent (σ := τ)) := by
  rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
  intro f hf
  rw [Ideal.mem_comap, Ideal.mem_comap, analyticCompHom_polynomialToConvergent]
  exact Ideal.mem_map_of_mem _ (hJ f hf)

/-! ### Vanishing of extended ideals on zero sets -/

/-- An element of the ideal generated by a polynomial ideal `J` in convergent power series vanishes
near the origin on the zero set of `J`. -/
theorem eventually_eval_eq_zero_of_mem_map {J : Ideal (MvPolynomial σ ℂ)}
    {E : convergentSubalgebra σ} (hE : E ∈ J.map (polynomialToConvergent (σ := σ))) :
    ∀ᶠ y in 𝓝 0, (∀ f ∈ J, MvPolynomial.eval y f = 0) → eval (E : MvPowerSeries σ ℂ) y = 0 := by
  induction hE using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, hf, rfl⟩ := hx
    refine Eventually.of_forall fun y hy => ?_
    rw [coe_polynomialToConvergent, eval_coe]
    exact hy f hf
  | zero => exact Eventually.of_forall fun y _ => by simp [eval_zero]
  | add x z _ _ hx hz =>
    filter_upwards [hx, hz, (mem_convergentSubalgebra.mp x.2).eval_add_eventuallyEq
      (mem_convergentSubalgebra.mp z.2)] with y h1 h2 h3 hy
    rw [Subalgebra.coe_add, h3, Pi.add_apply, h1 hy, h2 hy, add_zero]
  | smul a x _ hx =>
    filter_upwards [hx, (mem_convergentSubalgebra.mp a.2).eval_mul_eventuallyEq
      (mem_convergentSubalgebra.mp x.2)] with y h1 h2 hy
    rw [smul_eq_mul, Subalgebra.coe_mul, h2, Pi.mul_apply, h1 hy, mul_zero]

end Langlands.Analysis.ConvergentPowerSeries

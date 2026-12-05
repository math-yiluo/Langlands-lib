import Langlands.Analysis.SeveralComplex.PolynomialGrowthExtension
import Langlands.Analysis.SeveralComplex.PolynomialImplicitRoot
import Langlands.AlgebraicGeometry.PointTopology.NormedFinitePointProper
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Closed sets finite over affine space with analytic étale part are Zariski closed -/

open Filter Topology Metric

namespace Langlands.Analysis.SeveralComplex

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The polynomial map `ℂ^ι → ℂ^κ` with components `P k`. -/
noncomputable def polyMap (P : κ → MvPolynomial ι ℂ) (y : ι → ℂ) : κ → ℂ :=
  fun k => MvPolynomial.eval y (P k)

omit [Fintype ι] [Fintype κ] in
theorem continuous_polyMap (P : κ → MvPolynomial ι ℂ) : Continuous (polyMap P) :=
  continuous_pi fun k => MvPolynomial.continuous_eval (P k)

theorem analyticAt_polyMap (P : κ → MvPolynomial ι ℂ) (y : ι → ℂ) :
    AnalyticAt ℂ (polyMap P) y :=
  analyticAt_pi_iff.mpr fun k => AnalyticOnNhd.eval_mvPolynomial (P k) y trivial

/-- A closed set `Y ⊆ ℂ^ι` with a polynomial projection `polyMap P` to `ℂ^κ`, such that each
coordinate `y j` of a point of `Y` is a root of the monic polynomial `μ j` specialised at the
projection of `y`, and such that these specialisations have only simple roots over the
complement of the hypersurface `δ = 0`. -/
structure FiniteProjectionData (ι κ : Type*) [Fintype ι] [Fintype κ] where
  /-- The closed set. -/
  Y : Set (ι → ℂ)
  /-- The components of the projection. -/
  P : κ → MvPolynomial ι ℂ
  /-- The monic equations of the coordinates. -/
  μ : ι → Polynomial (MvPolynomial κ ℂ)
  /-- The discriminant-type polynomial. -/
  δ : MvPolynomial κ ℂ
  isClosed : IsClosed Y
  monic : ∀ j, (μ j).Monic
  root : ∀ y ∈ Y, ∀ j, ((μ j).map (MvPolynomial.eval (polyMap P y))).eval (y j) = 0
  δ_ne_zero : δ ≠ 0
  simple : ∀ c, MvPolynomial.eval c δ ≠ 0 → ∀ j t,
    ((μ j).map (MvPolynomial.eval c)).eval t = 0 →
      ((μ j).map (MvPolynomial.eval c)).derivative.eval t ≠ 0

namespace FiniteProjectionData

variable (D : FiniteProjectionData ι κ)

/-- The points of `Y` over `c`. -/
def fiber (c : κ → ℂ) : Set (ι → ℂ) := {y | y ∈ D.Y ∧ polyMap D.P y = c}

theorem map_monic (j : ι) (c : κ → ℂ) : ((D.μ j).map (MvPolynomial.eval c)).Monic :=
  (D.monic j).map _

theorem fiber_subset_piFinset (c : κ → ℂ) [DecidableEq ι] :
    D.fiber c ⊆ (Fintype.piFinset fun j => ((D.μ j).map (MvPolynomial.eval c)).roots.toFinset :
      Set (ι → ℂ)) := by
  rintro y ⟨hy, rfl⟩
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  intro j
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (D.map_monic j _).ne_zero]
  exact D.root y hy j

theorem fiber_finite (c : κ → ℂ) : (D.fiber c).Finite := by
  classical
  exact (Finset.finite_toSet _).subset (D.fiber_subset_piFinset c)

/-- A bound on the number of points of a fibre. -/
noncomputable def degreeBound : ℕ := ∏ j, (D.μ j).natDegree

theorem card_fiber_le (c : κ → ℂ) : (D.fiber_finite c).toFinset.card ≤ D.degreeBound := by
  classical
  have hsub : (D.fiber_finite c).toFinset ⊆
      Fintype.piFinset fun j => ((D.μ j).map (MvPolynomial.eval c)).roots.toFinset := by
    intro y hy
    rw [Set.Finite.mem_toFinset] at hy
    exact D.fiber_subset_piFinset c hy
  refine (Finset.card_le_card hsub).trans ?_
  rw [Fintype.card_piFinset]
  refine Finset.prod_le_prod fun j _ => ?_
  refine (Multiset.toFinset_card_le _).trans ?_
  refine (Polynomial.card_roots' _).trans ?_
  rw [(D.monic j).natDegree_map]

/-- The coordinate bound over `c` coming from the monic equations. -/
noncomputable def coordBound (c : κ → ℂ) : ℝ :=
  ∑ j, (1 + ∑ i ∈ Finset.range (D.μ j).natDegree, ‖MvPolynomial.eval c ((D.μ j).coeff i)‖)

theorem continuous_coordBound : Continuous D.coordBound :=
  continuous_finsetSum _ fun _ _ => continuous_const.add <|
    continuous_finsetSum _ fun _ _ => (MvPolynomial.continuous_eval _).norm

theorem norm_le_coordBound {y : ι → ℂ} (hy : y ∈ D.Y) : ‖y‖ ≤ D.coordBound (polyMap D.P y) := by
  have hj (j : ι) : ‖y j‖ ≤ 1 + ∑ i ∈ Finset.range (D.μ j).natDegree,
      ‖MvPolynomial.eval (polyMap D.P y) ((D.μ j).coeff i)‖ := by
    refine AlgebraicGeometry.PointTopology.norm_root_le_one_add_sum (D.μ j) (D.monic j)
      (MvPolynomial.eval (polyMap D.P y)) ?_
    rw [← Polynomial.eval_map]
    exact D.root y hy j
  have hnn (j : ι) : 0 ≤ 1 + ∑ i ∈ Finset.range (D.μ j).natDegree,
      ‖MvPolynomial.eval (polyMap D.P y) ((D.μ j).coeff i)‖ := by positivity
  refine (pi_norm_le_iff_of_nonneg (by unfold coordBound; positivity)).mpr fun j => ?_
  exact (hj j).trans (Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ j))

theorem isCompact_preimage {K : Set (κ → ℂ)} (hK : IsCompact K) :
    IsCompact {y | y ∈ D.Y ∧ polyMap D.P y ∈ K} := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn D.continuous_coordBound.continuousOn
  refine isCompact_of_isClosed_isBounded
    (D.isClosed.inter (hK.isClosed.preimage (continuous_polyMap D.P))) ?_
  refine (isBounded_closedBall (x := (0 : ι → ℂ)) (r := B)).subset ?_
  rintro y ⟨hy, hyK⟩
  rw [mem_closedBall, dist_zero_right]
  exact (D.norm_le_coordBound hy).trans ((le_abs_self _).trans (by simpa using hB _ hyK))

/-- Near a point of `Y` over the complement of `δ = 0`, the set `Y` lies in the graph of an
analytic map. -/
theorem exists_sheet {y : ι → ℂ} (hy : y ∈ D.Y)
    (hc : MvPolynomial.eval (polyMap D.P y) D.δ ≠ 0) :
    ∃ Φ : (κ → ℂ) → ι → ℂ, AnalyticAt ℂ Φ (polyMap D.P y) ∧ Φ (polyMap D.P y) = y ∧
      ∀ᶠ y' in 𝓝 y, y' ∈ D.Y → y' = Φ (polyMap D.P y') := by
  have h (j : ι) := exists_analyticAt_eq_of_eval_eq_zero (D.root y hy j)
    (D.simple _ hc j _ (D.root y hy j))
  choose φ hφa hφ0 hφev using h
  refine ⟨fun c j => φ j c, analyticAt_pi_iff.mpr hφa, funext hφ0, ?_⟩
  have hev (j : ι) : ∀ᶠ y' in 𝓝 y,
      ((D.μ j).map (MvPolynomial.eval (polyMap D.P y'))).eval (y' j) = 0 →
        y' j = φ j (polyMap D.P y') := by
    have ht : Tendsto (fun y' : ι → ℂ => (polyMap D.P y', y' j)) (𝓝 y)
        (𝓝 (polyMap D.P y, y j)) :=
      ((continuous_polyMap D.P).prodMk (continuous_apply j)).tendsto y
    exact ht.eventually (hφev j)
  filter_upwards [eventually_all.mpr hev] with y' hy' hy'Y
  funext j
  exact hy' j (D.root y' hy'Y j)

/-- Over a point `c` off `δ = 0` at which the projection is locally open on `Y`, the fibres
of nearby points are the values at those points of analytic sheets through the fibre of
`c`. -/
theorem exists_sheets (c : κ → ℂ) (hc : MvPolynomial.eval c D.δ ≠ 0)
    (hopen : ∀ y ∈ D.fiber c, ∀ U ∈ 𝓝 y, polyMap D.P '' (U ∩ D.Y) ∈ 𝓝 c) :
    ∃ Φ : (ι → ℂ) → (κ → ℂ) → ι → ℂ, (∀ y ∈ D.fiber c, AnalyticAt ℂ (Φ y) c) ∧
      ∀ᶠ c' in 𝓝 c, Set.InjOn (fun y => Φ y c') (D.fiber c) ∧
        D.fiber c' = (fun y => Φ y c') '' D.fiber c := by
  classical
  have hfin := D.fiber_finite c
  have hsheet : ∀ y ∈ D.fiber c, ∃ Φ : (κ → ℂ) → ι → ℂ, AnalyticAt ℂ Φ c ∧ Φ c = y ∧
      ∀ᶠ y' in 𝓝 y, y' ∈ D.Y → y' = Φ (polyMap D.P y') := by
    rintro y ⟨hy, rfl⟩
    exact D.exists_sheet hy hc
  choose! Φ hΦa hΦc hΦev using hsheet
  -- a radius separating the fibre and inside the sheet neighbourhoods
  have hε : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∀ y ∈ D.fiber c, ∀ y', dist y' y < ε → y' ∈ D.Y → y' = Φ y (polyMap D.P y')) ∧
      (∀ y ∈ D.fiber c, ∀ y'' ∈ D.fiber c, y ≠ y'' → 2 * ε < dist y y'') := by
    refine ((eventually_all_finite hfin).mpr fun y hy => ?_).and
      ((eventually_all_finite hfin).mpr fun y _ =>
        (eventually_all_finite hfin).mpr fun y'' _ => ?_)
    · obtain ⟨ε₀, hε₀, h⟩ := Metric.eventually_nhds_iff.mp (hΦev y hy)
      filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε y' hy'
      exact h (hy'.trans hε.2)
    · by_cases hyy : y = y''
      · exact Eventually.of_forall fun ε h => absurd hyy h
      · have hd : 0 < dist y y'' / 2 := half_pos (dist_pos.mpr hyy)
        filter_upwards [Ioo_mem_nhdsGT hd] with ε hε _
        linarith [hε.2]
  obtain ⟨ε, ⟨hεsheet, hεsep⟩, hεpos⟩ := (hε.and self_mem_nhdsWithin).exists
  have hεpos' : 0 < ε := hεpos
  -- every sheet stays in `Y` and in its ball
  have hon : ∀ y ∈ D.fiber c, ∀ᶠ c' in 𝓝 c,
      Φ y c' ∈ D.Y ∧ polyMap D.P (Φ y c') = c' ∧ dist (Φ y c') y < ε := by
    intro y hy
    filter_upwards [hopen y hy (ball y ε) (ball_mem_nhds y hεpos')] with c' hc'
    obtain ⟨y', ⟨hy'b, hy'Y⟩, rfl⟩ := hc'
    have heq := hεsheet y hy y' hy'b hy'Y
    rw [← heq]
    exact ⟨hy'Y, rfl, hy'b⟩
  -- nearby fibres stay near the fibre of `c`
  have hproper : ∀ᶠ c' in 𝓝 c, ∀ y' ∈ D.Y, polyMap D.P y' = c' →
      ∃ y ∈ D.fiber c, dist y' y < ε := by
    set S : Set (ι → ℂ) := {y | y ∈ D.Y ∧ polyMap D.P y ∈ closedBall c 1} ∩
      (⋃ y ∈ D.fiber c, ball y ε)ᶜ with hS
    have hScpt : IsCompact S := (D.isCompact_preimage (isCompact_closedBall c 1)).inter_right
      (isOpen_biUnion fun _ _ => isOpen_ball).isClosed_compl
    have hcS : c ∉ polyMap D.P '' S := by
      rintro ⟨y, ⟨⟨hyY, -⟩, hyU⟩, hyc⟩
      apply hyU
      exact Set.mem_biUnion (x := y) ⟨hyY, hyc⟩ (mem_ball_self hεpos')
    filter_upwards [(hScpt.image (continuous_polyMap D.P)).isClosed.isOpen_compl.mem_nhds hcS,
      ball_mem_nhds c one_pos] with c' hc'S hc'b y' hy'Y hy'c
    by_contra hne
    push Not at hne
    apply hc'S
    refine ⟨y', ⟨⟨hy'Y, ?_⟩, ?_⟩, hy'c⟩
    · rw [hy'c]
      exact ball_subset_closedBall hc'b
    · simp only [Set.mem_compl_iff, Set.mem_iUnion, mem_ball, not_exists, not_lt]
      exact hne
  refine ⟨Φ, hΦa, ?_⟩
  filter_upwards [(eventually_all_finite hfin).mpr hon, hproper] with c' hc'on hc'pr
  refine ⟨fun y₁ hy₁ y₂ hy₂ h12 => ?_, ?_⟩
  · by_contra hne
    have h1 := (hc'on y₁ hy₁).2.2
    have h2 := (hc'on y₂ hy₂).2.2
    have hsep := hεsep y₁ hy₁ y₂ hy₂ hne
    have htri : dist y₁ y₂ ≤ dist (Φ y₁ c') y₁ + dist (Φ y₂ c') y₂ := by
      calc dist y₁ y₂ ≤ dist y₁ (Φ y₁ c') + dist (Φ y₁ c') y₂ := dist_triangle _ _ _
        _ = dist (Φ y₁ c') y₁ + dist (Φ y₂ c') y₂ := by
          simp only at h12
          rw [dist_comm y₁, h12]
    linarith
  · ext y'
    constructor
    · rintro ⟨hy'Y, hy'c⟩
      obtain ⟨y, hy, hdist⟩ := hc'pr y' hy'Y hy'c
      refine ⟨y, hy, ?_⟩
      have := hεsheet y hy y' hdist hy'Y
      rw [hy'c] at this
      exact this.symm
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(hc'on y hy).1, (hc'on y hy).2.1⟩

end FiniteProjectionData

/-! ### Coefficients of products of linear factors and polynomial growth -/

section ProdCoeff

variable {E α : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The coefficients of `∏ (X - a i)` depend analytically on analytic roots `a i`. -/
theorem analyticAt_coeff_prod_X_sub_C (s : Finset α) {a : α → E → ℂ} {x : E}
    (ha : ∀ i ∈ s, AnalyticAt ℂ (a i) x) (k : ℕ) :
    AnalyticAt ℂ (fun x' => (∏ i ∈ s, (Polynomial.X - Polynomial.C (a i x'))).coeff k) x := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
    simp only [Finset.prod_empty]
    exact analyticAt_const
  | insert i s hi ih =>
    have ih' := ih fun j hj => ha j (Finset.mem_insert_of_mem hj)
    simp only [Finset.prod_insert hi, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    refine AnalyticAt.sub ?_ ((ha i (Finset.mem_insert_self i s)).mul (ih' k))
    cases k with
    | zero =>
      simp only [Polynomial.coeff_X_mul_zero]
      exact analyticAt_const
    | succ k =>
      simp only [Polynomial.coeff_X_mul]
      exact ih' k

end ProdCoeff

/-- The coefficients of `∏ (X - a i)` are bounded by `∏ (1 + ‖a i‖)`. -/
theorem norm_coeff_prod_X_sub_C_le {α : Type*} (s : Finset α) (a : α → ℂ) (k : ℕ) :
    ‖(∏ i ∈ s, (Polynomial.X - Polynomial.C (a i))).coeff k‖ ≤ ∏ i ∈ s, (1 + ‖a i‖) := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
    simp only [Finset.prod_empty, Polynomial.coeff_one]
    split_ifs <;> simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, sub_mul, Polynomial.coeff_sub,
      Polynomial.coeff_C_mul]
    have hX : ‖(Polynomial.X * ∏ j ∈ s, (Polynomial.X - Polynomial.C (a j))).coeff k‖ ≤
        ∏ j ∈ s, (1 + ‖a j‖) := by
      cases k with
      | zero =>
        rw [Polynomial.coeff_X_mul_zero, norm_zero]
        exact Finset.prod_nonneg fun j _ => by positivity
      | succ k =>
        rw [Polynomial.coeff_X_mul]
        exact ih k
    have h2 : ‖a i * (∏ j ∈ s, (Polynomial.X - Polynomial.C (a j))).coeff k‖ ≤
        ‖a i‖ * ∏ j ∈ s, (1 + ‖a j‖) := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (ih k) (norm_nonneg _)
    refine ((norm_sub_le _ _).trans (add_le_add hX h2)).trans (le_of_eq ?_)
    ring

section Growth

variable {E : Type*} [SeminormedAddCommGroup E]

private theorem growth_add {f g : E → ℝ} {C₁ C₂ : ℝ} {d₁ d₂ : ℕ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hf : ∀ x, f x ≤ C₁ * (1 + ‖x‖) ^ d₁) (hg : ∀ x, g x ≤ C₂ * (1 + ‖x‖) ^ d₂) (x : E) :
    f x + g x ≤ (C₁ + C₂) * (1 + ‖x‖) ^ (d₁ + d₂) := by
  have h1 : (1 : ℝ) ≤ 1 + ‖x‖ := le_add_of_nonneg_right (norm_nonneg x)
  have e1 : (1 + ‖x‖) ^ d₁ ≤ (1 + ‖x‖) ^ (d₁ + d₂) := pow_le_pow_right₀ h1 (Nat.le_add_right _ _)
  have e2 : (1 + ‖x‖) ^ d₂ ≤ (1 + ‖x‖) ^ (d₁ + d₂) := pow_le_pow_right₀ h1 (Nat.le_add_left _ _)
  calc f x + g x ≤ C₁ * (1 + ‖x‖) ^ d₁ + C₂ * (1 + ‖x‖) ^ d₂ := add_le_add (hf x) (hg x)
    _ ≤ C₁ * (1 + ‖x‖) ^ (d₁ + d₂) + C₂ * (1 + ‖x‖) ^ (d₁ + d₂) :=
        add_le_add (mul_le_mul_of_nonneg_left e1 hC₁) (mul_le_mul_of_nonneg_left e2 hC₂)
    _ = (C₁ + C₂) * (1 + ‖x‖) ^ (d₁ + d₂) := by ring

private theorem exists_growth_sum {α : Type*} (s : Finset α) (f : α → E → ℝ)
    (h : ∀ i ∈ s, ∃ C : ℝ, ∃ d : ℕ, 0 ≤ C ∧ ∀ x, f i x ≤ C * (1 + ‖x‖) ^ d) :
    ∃ C : ℝ, ∃ d : ℕ, 0 ≤ C ∧ ∀ x, ∑ i ∈ s, f i x ≤ C * (1 + ‖x‖) ^ d := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 0, le_rfl, fun x => by simp⟩
  | insert i s hi ih =>
    obtain ⟨C₁, d₁, hC₁, h₁⟩ := h i (Finset.mem_insert_self i s)
    obtain ⟨C₂, d₂, hC₂, h₂⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    refine ⟨C₁ + C₂, d₁ + d₂, add_nonneg hC₁ hC₂, fun x => ?_⟩
    rw [Finset.sum_insert hi]
    exact growth_add hC₁ hC₂ h₁ h₂ x

end Growth

/-- A complex polynomial function grows at most polynomially. -/
theorem exists_norm_eval_le (p : MvPolynomial κ ℂ) :
    ∃ C : ℝ, ∃ d : ℕ, 0 ≤ C ∧ ∀ c : κ → ℂ, ‖MvPolynomial.eval c p‖ ≤ C * (1 + ‖c‖) ^ d := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨‖a‖, 0, norm_nonneg a, fun c => by simp⟩
  | add p q hp hq =>
    obtain ⟨C₁, d₁, hC₁, h₁⟩ := hp
    obtain ⟨C₂, d₂, hC₂, h₂⟩ := hq
    refine ⟨C₁ + C₂, d₁ + d₂, add_nonneg hC₁ hC₂, fun c => ?_⟩
    rw [map_add]
    exact (norm_add_le _ _).trans (growth_add hC₁ hC₂ h₁ h₂ c)
  | mul_X p i hp =>
    obtain ⟨C, d, hC, h⟩ := hp
    refine ⟨C, d + 1, hC, fun c => ?_⟩
    rw [map_mul, MvPolynomial.eval_X, norm_mul, pow_succ, ← mul_assoc]
    have hci : ‖c i‖ ≤ 1 + ‖c‖ :=
      (norm_le_pi_norm c i).trans (le_add_of_nonneg_left zero_le_one)
    exact mul_le_mul (h c) hci (norm_nonneg _) (by positivity)

/-- The complement of the zero set of a nonzero complex polynomial is dense. -/
theorem dense_setOf_eval_ne_zero {δ : MvPolynomial κ ℂ} (hδ : δ ≠ 0) :
    Dense {c : κ → ℂ | MvPolynomial.eval c δ ≠ 0} := by
  rw [dense_iff_inter_open]
  rintro U hU ⟨c, hc⟩
  by_contra h
  have hz : (fun c' => MvPolynomial.eval c' δ) =ᶠ[𝓝 c] 0 := by
    filter_upwards [hU.mem_nhds hc] with c' hc'
    by_contra hne
    exact h ⟨c', hc', hne⟩
  have h0 := (AnalyticOnNhd.eval_mvPolynomial δ).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (Set.mem_univ c) hz
  exact hδ (MvPolynomial.funext fun x => by simpa using h0 (Set.mem_univ x))

/-- A linear form separating a point from the other points of a finite set. -/
theorem exists_linear_separating (S : Finset (ι → ℂ)) (ζ : ι → ℂ) :
    ∃ Λ : ι → ℂ, ∀ y ∈ S, y ≠ ζ → ∑ j, Λ j * y j ≠ ∑ j, Λ j * ζ j := by
  classical
  let e := Fintype.equivFin ι
  let p : (ι → ℂ) → Polynomial ℂ := fun y =>
    ∑ j, Polynomial.C (y j - ζ j) * Polynomial.X ^ (e j : ℕ)
  have hpeval : ∀ y t, (p y).eval t =
      ∑ j, t ^ (e j : ℕ) * y j - ∑ j, t ^ (e j : ℕ) * ζ j := by
    intro y t
    simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hp : ∀ y, y ≠ ζ → p y ≠ 0 := by
    intro y hy hp0
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hy
    have h := congrArg (fun q => Polynomial.coeff q (e j : ℕ)) hp0
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_zero] at h
    rw [Finset.sum_eq_single j] at h
    · have h' : y j - ζ j = 0 := by simpa using h
      exact hj (sub_eq_zero.mp h')
    · intro i _ hij
      rw [ite_eq_right_iff]
      intro hji
      exact absurd (e.injective (Fin.ext hji)).symm hij
    · intro hj'
      exact absurd (Finset.mem_univ j) hj'
  set r := ∏ y ∈ S.filter (· ≠ ζ), p y
  have hr : r ≠ 0 := Finset.prod_ne_zero_iff.mpr fun y hy => hp y (Finset.mem_filter.mp hy).2
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset r.roots.toFinset
  refine ⟨fun j => t ^ (e j : ℕ), fun y hy hyζ h => ?_⟩
  have hrt : r.eval t ≠ 0 := by
    intro h0
    exact ht (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hr).mpr h0))
  rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff] at hrt
  have := hrt y (Finset.mem_filter.mpr ⟨hy, hyζ⟩)
  rw [hpeval, h, sub_self] at this
  exact this rfl

namespace FiniteProjectionData

variable (D : FiniteProjectionData ι κ)

theorem coordBound_nonneg (c : κ → ℂ) : 0 ≤ D.coordBound c := by
  unfold coordBound
  positivity

theorem exists_coordBound_le :
    ∃ C : ℝ, ∃ d : ℕ, 0 ≤ C ∧ ∀ c, D.coordBound c ≤ C * (1 + ‖c‖) ^ d := by
  refine exists_growth_sum Finset.univ (fun j c => 1 + ∑ i ∈ Finset.range (D.μ j).natDegree,
    ‖MvPolynomial.eval c ((D.μ j).coeff i)‖) fun j _ => ?_
  obtain ⟨C, d, hC, h⟩ := exists_growth_sum (Finset.range (D.μ j).natDegree)
    (fun i c => ‖MvPolynomial.eval c ((D.μ j).coeff i)‖) fun i _ => exists_norm_eval_le _
  refine ⟨1 + C, d, by positivity, fun c => ?_⟩
  have h1 : (1 : ℝ) ≤ (1 + ‖c‖) ^ d := one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg c))
  calc 1 + ∑ i ∈ Finset.range (D.μ j).natDegree, ‖MvPolynomial.eval c ((D.μ j).coeff i)‖
      ≤ (1 + ‖c‖) ^ d + C * (1 + ‖c‖) ^ d := add_le_add h1 (h c)
    _ = (1 + C) * (1 + ‖c‖) ^ d := by ring

/-- The polynomial whose roots are the values of the linear form `Λ` on the fibre over `c`. -/
noncomputable def charPoly (Λ : ι → ℂ) (c : κ → ℂ) : Polynomial ℂ :=
  ∏ y ∈ (D.fiber_finite c).toFinset, (Polynomial.X - Polynomial.C (∑ j, Λ j * y j))

theorem natDegree_charPoly_le (Λ : ι → ℂ) (c : κ → ℂ) :
    (D.charPoly Λ c).natDegree ≤ D.degreeBound := by
  rw [charPoly, Polynomial.natDegree_finsetProd_X_sub_C_eq_card]
  exact D.card_fiber_le c

theorem eval_charPoly (Λ : ι → ℂ) (c : κ → ℂ) (w : ℂ) :
    (D.charPoly Λ c).eval w = ∏ y ∈ (D.fiber_finite c).toFinset, (w - ∑ j, Λ j * y j) := by
  rw [charPoly, Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]

theorem eval_charPoly_self (Λ : ι → ℂ) {y : ι → ℂ} (hy : y ∈ D.Y) :
    (D.charPoly Λ (polyMap D.P y)).eval (∑ j, Λ j * y j) = 0 := by
  rw [eval_charPoly]
  exact Finset.prod_eq_zero ((D.fiber_finite _).mem_toFinset.mpr ⟨hy, rfl⟩) (sub_self _)

theorem norm_linear_le (Λ : ι → ℂ) {y : ι → ℂ} (hy : y ∈ D.Y) :
    ‖∑ j, Λ j * y j‖ ≤ (∑ j, ‖Λ j‖) * D.coordBound (polyMap D.P y) := by
  calc ‖∑ j, Λ j * y j‖ ≤ ∑ j, ‖Λ j * y j‖ := norm_sum_le _ _
    _ ≤ ∑ j, ‖Λ j‖ * D.coordBound (polyMap D.P y) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm y j).trans (D.norm_le_coordBound hy))
          (norm_nonneg _)
    _ = (∑ j, ‖Λ j‖) * D.coordBound (polyMap D.P y) := (Finset.sum_mul ..).symm

theorem norm_coeff_charPoly_le (Λ : ι → ℂ) (c : κ → ℂ) (k : ℕ) :
    ‖(D.charPoly Λ c).coeff k‖ ≤ (1 + (∑ j, ‖Λ j‖) * D.coordBound c) ^ D.degreeBound := by
  unfold charPoly
  refine (norm_coeff_prod_X_sub_C_le (D.fiber_finite c).toFinset (fun y => ∑ j, Λ j * y j)
    k).trans ?_
  have hb : 1 ≤ 1 + (∑ j, ‖Λ j‖) * D.coordBound c :=
    le_add_of_nonneg_right (mul_nonneg (by positivity) (D.coordBound_nonneg c))
  calc ∏ y ∈ (D.fiber_finite c).toFinset, (1 + ‖∑ j, Λ j * y j‖)
      ≤ ∏ _y ∈ (D.fiber_finite c).toFinset, (1 + (∑ j, ‖Λ j‖) * D.coordBound c) := by
        refine Finset.prod_le_prod₀ (fun y _ => by positivity) fun y hy => ?_
        obtain ⟨hyY, hyc⟩ := (D.fiber_finite c).mem_toFinset.mp hy
        have := D.norm_linear_le Λ hyY
        rw [hyc] at this
        linarith
    _ = (1 + (∑ j, ‖Λ j‖) * D.coordBound c) ^ (D.fiber_finite c).toFinset.card :=
        Finset.prod_const _
    _ ≤ _ := pow_le_pow_right₀ hb (D.card_fiber_le c)

theorem exists_norm_coeff_charPoly_le (Λ : ι → ℂ) :
    ∃ C : ℝ, ∃ d : ℕ, ∀ c k, ‖(D.charPoly Λ c).coeff k‖ ≤ C * (1 + ‖c‖) ^ d := by
  obtain ⟨A, d, hA, h⟩ := D.exists_coordBound_le
  set L := ∑ j, ‖Λ j‖ with hL_def
  have hL : 0 ≤ L := by positivity
  refine ⟨(1 + L * A) ^ D.degreeBound, d * D.degreeBound, fun c k =>
    (D.norm_coeff_charPoly_le Λ c k).trans ?_⟩
  rw [pow_mul, ← mul_pow]
  have h1 : (1 : ℝ) ≤ (1 + ‖c‖) ^ d := one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg c))
  have hle : 1 + L * D.coordBound c ≤ (1 + L * A) * (1 + ‖c‖) ^ d := by
    calc 1 + L * D.coordBound c ≤ (1 + ‖c‖) ^ d + L * (A * (1 + ‖c‖) ^ d) :=
          add_le_add h1 (mul_le_mul_of_nonneg_left (h c) hL)
      _ = (1 + L * A) * (1 + ‖c‖) ^ d := by ring
  exact pow_le_pow_left₀ (add_nonneg zero_le_one (mul_nonneg hL (D.coordBound_nonneg c))) hle _

/-- Over a point off `δ = 0` where the projection is locally open on `Y`, the coefficients of
`charPoly` are analytic. -/
theorem analyticAt_coeff_charPoly (Λ : ι → ℂ) {c : κ → ℂ} (hc : MvPolynomial.eval c D.δ ≠ 0)
    (hopen : ∀ y ∈ D.fiber c, ∀ U ∈ 𝓝 y, polyMap D.P '' (U ∩ D.Y) ∈ 𝓝 c) (k : ℕ) :
    AnalyticAt ℂ (fun c' => (D.charPoly Λ c').coeff k) c := by
  classical
  obtain ⟨Φ, hΦa, hΦev⟩ := D.exists_sheets c hc hopen
  have hsum : ∀ y ∈ (D.fiber_finite c).toFinset,
      AnalyticAt ℂ (fun c' => ∑ j, Λ j * Φ y c' j) c := by
    intro y hy
    have hΦ := analyticAt_pi_iff.mp (hΦa y ((D.fiber_finite c).mem_toFinset.mp hy))
    exact Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul (hΦ j)
  refine (analyticAt_coeff_prod_X_sub_C (D.fiber_finite c).toFinset hsum k).congr ?_
  filter_upwards [hΦev] with c' hc'
  obtain ⟨hinj, hfib⟩ := hc'
  have hfs : (D.fiber_finite c').toFinset =
      (D.fiber_finite c).toFinset.image (fun y => Φ y c') := by
    ext y'
    simp only [Set.Finite.mem_toFinset, Finset.mem_image, hfib, Set.mem_image]
  have hinj' : Set.InjOn (fun y => Φ y c') ↑(D.fiber_finite c).toFinset := by
    rw [Set.Finite.coe_toFinset]
    exact hinj
  show _ = (D.charPoly Λ c').coeff k
  rw [charPoly, hfs, Finset.prod_image hinj']

/-- If the polynomial function `q` agrees off `δ = 0` with the evaluation at `w` of `charPoly`,
then each zero `c` of `q` lies under a point of `Y` at which `Λ` takes the value `w`. -/
theorem exists_mem_of_eq_zero {Λ : ι → ℂ} {w : ℂ} {q : (κ → ℂ) → ℂ} (hq : Continuous q)
    (hgood : ∀ c', MvPolynomial.eval c' D.δ ≠ 0 → q c' = (D.charPoly Λ c').eval w)
    {c : κ → ℂ} (hc : q c = 0) : ∃ y ∈ D.Y, polyMap D.P y = c ∧ ∑ j, Λ j * y j = w := by
  by_contra hne
  push Not at hne
  set K := {y | y ∈ D.Y ∧ polyMap D.P y ∈ closedBall c 1}
  have hK : IsCompact K := D.isCompact_preimage (isCompact_closedBall c 1)
  let h : (ι → ℂ) → (κ → ℂ) × ℂ := fun y => (polyMap D.P y, ∑ j, Λ j * y j)
  have hh : Continuous h := (continuous_polyMap D.P).prodMk
    (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j))
  have hL : IsClosed (h '' K) := (hK.image hh).isClosed
  have hnot : (c, w) ∉ h '' K := by
    rintro ⟨y, ⟨hyY, -⟩, hy⟩
    simp only [h, Prod.mk.injEq] at hy
    exact hne y hyY hy.1 hy.2
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hL.isOpen_compl (c, w) hnot
  set η := min ε 1 with hη_def
  have hη : 0 < η := lt_min hε one_pos
  have hfar : ∀ c', dist c' c < η → ∀ y ∈ D.fiber c', η ≤ ‖w - ∑ j, Λ j * y j‖ := by
    rintro c' hc' y ⟨hyY, rfl⟩
    by_contra hlt
    push Not at hlt
    refine hball ?_ ⟨y, ⟨hyY, mem_closedBall.mpr (hc'.le.trans (min_le_right _ _))⟩, rfl⟩
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨hc'.trans_le (min_le_left _ _), ?_⟩
    rw [dist_comm, dist_eq_norm]
    exact hlt.trans_le (min_le_left _ _)
  obtain ⟨ρ, hρ, hρq⟩ := Metric.continuousAt_iff.mp hq.continuousAt (η ^ D.degreeBound)
    (by positivity)
  obtain ⟨c', hc'δ, hc'b⟩ := (dense_setOf_eval_ne_zero D.δ_ne_zero).exists_mem_open
    (isOpen_ball (x := c) (ε := min ρ η)) (nonempty_ball.mpr (lt_min hρ hη))
  rw [mem_ball, lt_min_iff] at hc'b
  have hsmall : ‖q c'‖ < η ^ D.degreeBound := by
    have := hρq hc'b.1
    rwa [hc, dist_zero_right] at this
  have hlarge : η ^ D.degreeBound ≤ ‖q c'‖ := by
    rw [hgood c' hc'δ, eval_charPoly, norm_prod]
    calc η ^ D.degreeBound ≤ η ^ (D.fiber_finite c').toFinset.card :=
          pow_le_pow_of_le_one hη.le (min_le_right _ _) (D.card_fiber_le c')
      _ = ∏ _y ∈ (D.fiber_finite c').toFinset, η := (Finset.prod_const _).symm
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => hη.le) fun y hy =>
          hfar c' hc'b.2 y ((D.fiber_finite c').mem_toFinset.mp hy)
  linarith

/-- The projection is locally open at a point of `Y` off `δ = 0` through which `Y` contains
an analytic parametrised piece with injective differential of dimension at least `card κ`. -/
theorem image_mem_nhds_of_param {n : ℕ} (hcard : Fintype.card κ ≤ n) {y : ι → ℂ}
    (hy : y ∈ D.Y) (hc : MvPolynomial.eval (polyMap D.P y) D.δ ≠ 0)
    {u : (Fin n → ℂ) → ι → ℂ} {a : Fin n → ℂ} (hu : AnalyticAt ℂ u a) (hua : u a = y)
    (huY : ∀ᶠ a' in 𝓝 a, u a' ∈ D.Y) (hinj : Function.Injective (fderiv ℂ u a))
    {U : Set (ι → ℂ)} (hU : U ∈ 𝓝 y) :
    polyMap D.P '' (U ∩ D.Y) ∈ 𝓝 (polyMap D.P y) := by
  subst hua
  obtain ⟨Φ, hΦa, -, hΦev⟩ := D.exists_sheet hy hc
  set g : (Fin n → ℂ) → κ → ℂ := fun a' => polyMap D.P (u a') with hg_def
  have hga : AnalyticAt ℂ g a := (analyticAt_polyMap D.P (u a)).comp hu
  have hcont : Tendsto u (𝓝 a) (𝓝 (u a)) := hu.continuousAt.tendsto
  have hueq : u =ᶠ[𝓝 a] fun a' => Φ (g a') := by
    filter_upwards [hcont.eventually hΦev, huY] with a' h1 h2
    exact h1 h2
  have hderiv : fderiv ℂ u a = (fderiv ℂ Φ (g a)).comp (fderiv ℂ g a) := by
    rw [hueq.fderiv_eq]
    exact fderiv_comp a hΦa.differentiableAt hga.differentiableAt
  have hginj : Function.Injective (fderiv ℂ g a) := by
    intro v w hvw
    apply hinj
    rw [hderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hvw]
  let L : (Fin n → ℂ) →ₗ[ℂ] κ → ℂ := (fderiv ℂ g a : (Fin n → ℂ) →ₗ[ℂ] κ → ℂ)
  have hLinj : Function.Injective L := hginj
  have hrank : Module.finrank ℂ (Fin n → ℂ) = Module.finrank ℂ (κ → ℂ) := by
    have hle := LinearMap.finrank_le_finrank_of_injective hLinj
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hle ⊢
    omega
  have hLsurj : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).mp hLinj
  let e : (Fin n → ℂ) ≃L[ℂ] (κ → ℂ) :=
    (LinearEquiv.ofBijective L ⟨hLinj, hLsurj⟩).toContinuousLinearEquiv
  have hstrict : HasStrictFDerivAt g (e : (Fin n → ℂ) →L[ℂ] κ → ℂ) a := by
    have he : (e : (Fin n → ℂ) →L[ℂ] κ → ℂ) = fderiv ℂ g a := by
      ext v
      rfl
    rw [he]
    exact hga.hasStrictFDerivAt
  have hmap := hstrict.map_nhds_eq_of_equiv
  have hV : {a' | u a' ∈ U ∧ u a' ∈ D.Y} ∈ 𝓝 a := Filter.inter_mem (hcont hU) huY
  change polyMap D.P '' (U ∩ D.Y) ∈ 𝓝 (g a)
  rw [← hmap]
  refine Filter.mem_of_superset (Filter.image_mem_map hV) ?_
  rintro _ ⟨a', ⟨h1, h2⟩, rfl⟩
  exact ⟨u a', ⟨h1, h2⟩, rfl⟩

/-- **Zariski closedness criterion.** Let `Y ⊆ ℂ^ι` be finite over `ℂ^κ` in the sense of
`FiniteProjectionData`. Suppose that the points of `Y` over the complement of `δ = 0` are dense
in `Y`, and that near each of them `Y` contains an analytic parametrised piece through the point,
with injective differential, of dimension `n ≥ card κ`. Then every point at which all
polynomials vanishing on `Y` vanish lies in `Y`. -/
theorem mem_of_forall_eval_eq_zero {n : ℕ} (hcard : Fintype.card κ ≤ n)
    (hdense : ∀ y ∈ D.Y,
      y ∈ closure {y' | y' ∈ D.Y ∧ MvPolynomial.eval (polyMap D.P y') D.δ ≠ 0})
    (hloc : ∀ y ∈ D.Y, MvPolynomial.eval (polyMap D.P y) D.δ ≠ 0 →
      ∃ (u : (Fin n → ℂ) → ι → ℂ) (a : Fin n → ℂ), AnalyticAt ℂ u a ∧ u a = y ∧
        (∀ᶠ a' in 𝓝 a, u a' ∈ D.Y) ∧ Function.Injective (fderiv ℂ u a))
    {ζ : ι → ℂ} (hζ : ∀ F : MvPolynomial ι ℂ, (∀ y ∈ D.Y, MvPolynomial.eval y F = 0) →
      MvPolynomial.eval ζ F = 0) : ζ ∈ D.Y := by
  classical
  have hopen : ∀ c, MvPolynomial.eval c D.δ ≠ 0 → ∀ y ∈ D.fiber c, ∀ U ∈ 𝓝 y,
      polyMap D.P '' (U ∩ D.Y) ∈ 𝓝 c := by
    rintro c hc y ⟨hy, rfl⟩ U hU
    obtain ⟨u, a, hu, hua, huY, hinj⟩ := hloc y hy hc
    exact D.image_mem_nhds_of_param hcard hy hc hu hua huY hinj hU
  set c := polyMap D.P ζ with hc_def
  obtain ⟨Λ, hΛ⟩ := exists_linear_separating (D.fiber_finite c).toFinset ζ
  set w := ∑ j, Λ j * ζ j with hw_def
  obtain ⟨Cb, d, hb⟩ := D.exists_norm_coeff_charPoly_le Λ
  have hQ : ∀ k, ∃ q : MvPolynomial κ ℂ, ∀ c', MvPolynomial.eval c' D.δ ≠ 0 →
      MvPolynomial.eval c' q = (D.charPoly Λ c').coeff k := fun k =>
    exists_mvPolynomial_eq_of_analyticAt_of_growth D.δ_ne_zero
      (fun c' hc' => D.analyticAt_coeff_charPoly Λ hc' (hopen c' hc') k) (fun c' _ => hb c' k)
  choose Q hQ using hQ
  set E := D.degreeBound with hE_def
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
  have hζ0 : ∑ k ∈ Finset.range (E + 1), MvPolynomial.eval c (Q k) * w ^ k = 0 := by
    rw [← hF]
    exact hζ F hFY
  have hqcont : Continuous fun c' : κ → ℂ =>
      ∑ k ∈ Finset.range (E + 1), MvPolynomial.eval c' (Q k) * w ^ k :=
    continuous_finsetSum _ fun k _ => (MvPolynomial.continuous_eval _).mul continuous_const
  obtain ⟨y, hyY, hyc, hyw⟩ := D.exists_mem_of_eq_zero hqcont
    (fun c' hc' => (hgood c' hc' w).symm) hζ0
  by_contra hζY
  refine hΛ y ((D.fiber_finite c).mem_toFinset.mpr ⟨hyY, hyc⟩) ?_ hyw
  rintro rfl
  exact hζY hyY

end FiniteProjectionData

end Langlands.Analysis.SeveralComplex

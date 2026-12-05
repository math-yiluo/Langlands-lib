import Langlands.Analysis.SeveralComplex.HyperplaneRiemannExtension
import Langlands.Analysis.SeveralComplex.KummerCoveringLifts
import Langlands.Analysis.SeveralComplex.DifferentiableAnalytic

/-! # Bounded holomorphic functions on a Kummer covering

For a finite covering of a punctured polydisc, let `Ω` be an open subset of the full
polydisc. The holomorphic functions on the covering above `Ω` that are locally bounded
over every point of `Ω` form a free module over the holomorphic functions on `Ω`, acting
by pullback. The restrictions of a single finite family of uniformly bounded holomorphic
functions give these bases. The family is constructed from the monomials on a Kummer
cover and the corresponding eigenspaces of the permutation action on the lifts. -/

noncomputable section

open Set Filter Topology

namespace Langlands.Analysis.SeveralComplex

variable {ι : Type} {E : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace E]
variable {p : E → ι → ℂ} {S : Finset ι} {ε : ℝ}

/-- A function on a covering is holomorphic at `t` when its germ is pulled back from a
holomorphic germ at `p t`. -/
def IsCoveringAnalyticAt (p : E → ι → ℂ) (f : E → ℂ) (t : E) : Prop :=
  ∃ g : (ι → ℂ) → ℂ, AnalyticAt ℂ g (p t) ∧ f =ᶠ[𝓝 t] g ∘ p

/-- Local boundedness over `Ω` includes boundedness near points where the covering has
no fibre. The bound is required only over `Ω`. -/
def IsLocallyBoundedOver (p : E → ι → ℂ) (Ω : Set (ι → ℂ)) (f : E → ℂ) : Prop :=
  ∀ z ∈ Ω, ∃ U ∈ 𝓝 z, ∃ C : ℝ, ∀ t, p t ∈ U ∩ Ω → ‖f t‖ ≤ C

namespace KummerLifts

variable (L : KummerLifts p S ε)

local notation "m" => kummerExponents S L.N
local notation "D" => kummerDomain S ε L.N
local notation "K" => kummerMap m

omit [Fintype ι] in
private theorem exponent_ne_zero (i : ι) : m i ≠ 0 := by
  by_cases hi : i ∈ S <;> simp [kummerExponents, hi, L.N_pos.ne']

omit [Fintype ι] in
private theorem mem_domain_of_image {w : ι → ℂ} (hw : ∀ i ∈ S, w i ≠ 0)
    (hball : ∀ i, ‖K w i‖ < ε) : w ∈ D := by
  exact ⟨hball, fun i hi => pow_ne_zero _ (hw i hi)⟩

omit [Fintype ι] in
private theorem rootsMul_mem (k : ι → ℕ) {w : ι → ℂ} (hw : w ∈ D) :
    rootsMul m k w ∈ D := by
  change K (rootsMul m k w) ∈ puncturedPolydisc S ε
  rwa [kummerMap_rootsMul]

omit [Fintype ι] in
private theorem nonzero_of_exponent_gt_one {w : ι → ℂ} (hw : w ∈ D) (i : ι)
    (hi : 1 < m i) : w i ≠ 0 := by
  apply ne_zero_of_mem_kummerDomain L.N_pos.ne' hw i
  by_contra hn
  simp [kummerExponents, hn] at hi

omit [Fintype ι] in
private theorem exists_preimage {z : ι → ℂ} (hz : z ∈ puncturedPolydisc S ε) :
    ∃ w ∈ D, K w = z := by
  let w := kummerRoot S L.N (expMap S (logBase S ε)) z
  have hw : K w = z := kummerMap_kummerRoot L.N_pos.ne'
    (expMap_ne_zero S (logBase S ε)) z
  exact ⟨w, by change K w ∈ puncturedPolydisc S ε; rwa [hw], hw⟩

/-- The scalar by which multiplication by the roots of unity indexed by `k` acts on the
monomial with exponent `b`. -/
def monomialCharacter (b k : ι → ℕ) : ℂ := ∏ i, (unitRoot (m i) ^ k i) ^ b i

private theorem monomial_rootsMul_eq (b k : ι → ℕ) (w : ι → ℂ) :
    monomial b (rootsMul m k w) = monomialCharacter L b k * monomial b w := by
  simp only [monomial, rootsMul, mul_pow, monomialCharacter, Finset.prod_mul_distrib]

/-- The functions on the lift indices that transform by the character of `b`. -/
def characterSpace (b : ι → ℕ) : Submodule ℂ (L.A → ℂ) where
  carrier := {u | ∀ k α, u (L.act k α) = monomialCharacter L b k * u α}
  zero_mem' := by simp
  add_mem' hu hv := by
    intro k α
    simp only [Pi.add_apply, hu k α, hv k α, mul_add]
  smul_mem' c u hu := by
    intro k α
    simp only [Pi.smul_apply, smul_eq_mul, hu k α]
    ring

private theorem character_mem {b : ι → ℕ} (u : characterSpace L b) (k : ι → ℕ) (α : L.A) :
    u.val (L.act k α) = monomialCharacter L b k * u.val α := u.property k α

private theorem compatible_values {b : ι → ℕ} (u : characterSpace L b)
    {α β : L.A} {w v : ι → ℂ} (hw : w ∈ D) (hv : v ∈ D)
    (he : L.lift β v = L.lift α w) :
    monomial b v * u.val β = monomial b w * u.val α := by
  have heq : K v = K w := by rw [← L.map_lift β v hv, he, L.map_lift α w hw]
  obtain ⟨k, _, rfl⟩ := exists_rootsMul_of_kummerMap_eq (exponent_ne_zero L) heq
  rw [L.lift_rootsMul β k w hw] at he
  rw [← L.eq_of_lift_eq _ _ w hw he, character_mem L u k β, monomial_rootsMul_eq]
  ring

/-- The monomial with coefficient vector `u`, descended via the Kummer lifts. -/
def descendMonomial {b : ι → ℕ} (u : characterSpace L b) (t : E) : ℂ := by
  classical
  exact if h : p t ∈ puncturedPolydisc S ε then
    monomial b (L.exists_lift_eq t h).choose_spec.choose * u.val (L.exists_lift_eq t h).choose
  else 0

theorem descendMonomial_lift {b : ι → ℕ} (u : characterSpace L b) (α : L.A)
    {w : ι → ℂ} (hw : w ∈ D) :
    descendMonomial L u (L.lift α w) = monomial b w * u.val α := by
  have h : p (L.lift α w) ∈ puncturedPolydisc S ε := L.map_lift α w hw ▸ hw
  rw [descendMonomial, dite_eq_left h]
  exact compatible_values L u hw (L.exists_lift_eq _ h).choose_spec.choose_spec.1
    (L.exists_lift_eq _ h).choose_spec.choose_spec.2

private theorem differentiable_monomial (b : ι → ℕ) : Differentiable ℂ (monomial b) := by
  intro w
  unfold monomial
  have h (i : ι) : DifferentiableAt ℂ (fun z : ι → ℂ => z i ^ b i) w :=
    (differentiableAt_apply i w).pow (b i)
  classical
  exact (HasFDerivAt.finsetProd fun i _ => (h i).hasFDerivAt).differentiableAt

theorem isCoveringAnalyticAt_descendMonomial (hp : Continuous p) {b : ι → ℕ}
    (u : characterSpace L b) {t : E} (ht : p t ∈ puncturedPolydisc S ε) :
    IsCoveringAnalyticAt p (descendMonomial L u) t := by
  obtain ⟨α, w, hw, rfl⟩ := L.exists_lift_eq t ht
  have hn := ne_zero_of_mem_kummerDomain L.N_pos.ne' hw
  let root := kummerRoot S L.N w
  refine ⟨fun z => monomial b (root z) * u.val α, ?_, ?_⟩
  · rw [L.map_lift α w hw]
    obtain ⟨U, hUdiff, hU, hwU⟩ := mem_nhds_iff.1 (eventually_differentiableAt_kummerRoot hn)
    have hroot : AnalyticAt ℂ root (K w) :=
      analyticAt_of_differentiableOn hU (fun z hz => (hUdiff hz).differentiableWithinAt) hwU
    have hmono : AnalyticAt ℂ (monomial b) (root (K w)) :=
      analyticAt_of_differentiableOn isOpen_univ (differentiable_monomial b).differentiableOn trivial
    exact (hmono.comp hroot).mul analyticAt_const
  · filter_upwards [L.eventually_lift_kummerRoot α w hw, hp.continuousAt.eventually_mem
      ((isOpen_puncturedPolydisc S ε).mem_nhds ht)] with t' h1 h2
    have hroot : root (p t') ∈ D := by
      change K (root (p t')) ∈ puncturedPolydisc S ε
      rwa [kummerMap_kummerRoot L.N_pos.ne' hn]
    change descendMonomial L u t' = monomial b (root (p t')) * u.val α
    exact (congrArg (descendMonomial L u) h1).symm.trans (descendMonomial_lift L u α hroot)

theorem exists_bound_descendMonomial {b : ι → ℕ} (u : characterSpace L b) :
    ∃ C : ℝ, ∀ t, p t ∈ puncturedPolydisc S ε → ‖descendMonomial L u t‖ ≤ C := by
  let : Fintype L.A := L.finite_A.fintype
  refine ⟨(∏ i, (max 1 ε) ^ b i) * ∑ α : L.A, ‖u.val α‖, ?_⟩
  intro t ht
  obtain ⟨α, w, hw, rfl⟩ := L.exists_lift_eq t ht
  rw [descendMonomial_lift L u α hw, norm_mul]
  refine mul_le_mul ?_ (Finset.single_le_sum (fun β _ => norm_nonneg (u.val β))
    (Finset.mem_univ α)) (norm_nonneg _) (by positivity)
  rw [monomial, norm_prod]
  apply Finset.prod_le_prod₀ (fun i _ => norm_nonneg _)
  intro i _
  rw [norm_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  by_contra! h
  have hwi : 1 ≤ ‖w i‖ := (le_max_left 1 ε).trans h.le
  have hpow : ‖w i‖ ^ m i < ε := by
    rw [← norm_pow]
    exact hw.1 i
  exact (not_lt_of_ge ((le_max_right 1 ε).trans h.le))
    ((le_self_pow₀ hwi (exponent_ne_zero L i)).trans_lt hpow)

/-! ### Holomorphic coefficient functions -/

variable {Ω : Set (ι → ℂ)}

private theorem mem_domain_of_mem_preimage_ball (hε : 0 < ε) (hΩε : Ω ⊆ Metric.ball 0 ε)
    {w : ι → ℂ} (hw : K w ∈ Ω) (hne : ∀ i ∈ S, w i ≠ 0) : w ∈ D := by
  apply mem_domain_of_image L hne
  simpa only [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hε] using hΩε hw

private theorem differentiable_kummerMap : Differentiable ℂ K := by
  intro w
  apply differentiableAt_pi.2
  intro i
  exact (differentiableAt_apply i w).pow (m i)

private theorem exists_extend_lift (hε : 0 < ε) (hΩ : IsOpen Ω) (hΩε : Ω ⊆ Metric.ball 0 ε)
    {f : E → ℂ} (hf : ∀ t, p t ∈ Ω → IsCoveringAnalyticAt p f t)
    (hb : IsLocallyBoundedOver p Ω f) (α : L.A) :
    ∃ F : (ι → ℂ) → ℂ, DifferentiableOn ℂ F (K ⁻¹' Ω) ∧
      ∀ w ∈ D, K w ∈ Ω → F w = f (L.lift α w) := by
  have hU : IsOpen (K ⁻¹' Ω) := hΩ.preimage (continuous_kummerMap m)
  have hD : IsOpen D := isOpen_kummerDomain S ε L.N
  have hdiff : DifferentiableOn ℂ (f ∘ L.lift α)
      ((K ⁻¹' Ω) ∩ {w | ∀ i ∈ S, w i ≠ 0}) := by
    intro w hw
    have hwD := mem_domain_of_mem_preimage_ball L hε hΩε hw.1 hw.2
    obtain ⟨g, hg, hEq⟩ := hf (L.lift α w) (by rw [L.map_lift α w hwD]; exact hw.1)
    rw [L.map_lift α w hwD] at hg
    have hcont := (L.continuousOn_lift α).continuousAt (hD.mem_nhds hwD)
    have hnear : f ∘ L.lift α =ᶠ[𝓝 w] g ∘ K := by
      filter_upwards [hcont.eventually hEq, hD.mem_nhds hwD] with w' he hw'
      exact he.trans (congrArg g (L.map_lift α w' hw'))
    exact ((hg.differentiableAt.comp w (differentiable_kummerMap L w)).congr_of_eventuallyEq
      hnear).differentiableWithinAt
  have hbound : ∀ w ∈ K ⁻¹' Ω, ∃ C : ℝ, ∀ᶠ w' in 𝓝 w,
      (∀ i ∈ S, w' i ≠ 0) → ‖f (L.lift α w')‖ ≤ C := by
    intro w hw
    obtain ⟨U, hU, C, hC⟩ := hb (K w) hw
    refine ⟨C, ?_⟩
    filter_upwards [(continuous_kummerMap m).continuousAt.preimage_mem_nhds hU,
      (hΩ.preimage (continuous_kummerMap m)).mem_nhds hw] with w' hU' hΩ' hn
    have hw'D := mem_domain_of_mem_preimage_ball L hε hΩε hΩ' hn
    apply hC (L.lift α w')
    rw [L.map_lift α w' hw'D]
    exact ⟨hU', hΩ'⟩
  obtain ⟨F, hF, hEq⟩ := exists_differentiableOn_extension_coord S hU hdiff hbound
  exact ⟨F, hF, fun w hw hwΩ => hEq ⟨hwΩ, ne_zero_of_mem_kummerDomain L.N_pos.ne' hw⟩⟩

private theorem exists_character_coefficients (hε : 0 < ε) (hΩ : IsOpen Ω)
    (hΩε : Ω ⊆ Metric.ball 0 ε) {f : E → ℂ}
    (hf : ∀ t, p t ∈ Ω → IsCoveringAnalyticAt p f t) (hb : IsLocallyBoundedOver p Ω f) :
    ∃ h : L.A → (ι → ℕ) → (ι → ℂ) → ℂ,
      (∀ α b, DifferentiableOn ℂ (h α b) Ω) ∧
      (∀ α, ∀ w ∈ D, K w ∈ Ω →
        f (L.lift α w) = ∑ b ∈ exponents m, monomial b w * h α b (K w)) ∧
      ∀ b ∈ exponents m, ∀ z ∈ Ω ∩ puncturedPolydisc S ε,
        (fun α => h α b z) ∈ characterSpace L b := by
  choose F hF hEq using fun α => exists_extend_lift L hε hΩ hΩε hf hb α
  choose h hd he using fun α =>
    exists_sum_monomial_mul_comp_kummerMap hΩ (exponent_ne_zero L) (hF α)
  have heval (α : L.A) (w : ι → ℂ) (hw : w ∈ D) (hwΩ : K w ∈ Ω) :
      f (L.lift α w) = ∑ b ∈ exponents m, monomial b w * h α b (K w) :=
    (hEq α w hw hwΩ).symm.trans (he α w hwΩ)
  refine ⟨h, hd, heval, fun b hb z hz => ?_⟩
  obtain ⟨w, hw, hzw⟩ := exists_preimage L hz.2
  intro k α
  let c : (ι → ℕ) → ℂ := fun b' =>
    monomialCharacter L b' k * h α b' z - h (L.act k α) b' z
  have hzero (v : ι → ℂ) (hv : v ∈ D) (hKv : K v = z) :
      ∑ b' ∈ exponents m, monomial b' v * c b' = 0 := by
    have hrot := heval α (rootsMul m k v) (rootsMul_mem L k hv)
      (by rw [kummerMap_rootsMul, hKv]; exact hz.1)
    rw [L.lift_rootsMul α k v hv, kummerMap_rootsMul, hKv] at hrot
    have horig := heval (L.act k α) v hv (hKv.symm ▸ hz.1)
    rw [hKv] at horig
    calc
      _ = (∑ b' ∈ exponents m, monomial b' (rootsMul m k v) * h α b' z) -
          ∑ b' ∈ exponents m, monomial b' v * h (L.act k α) b' z := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro b' _
        rw [monomial_rootsMul_eq L]
        dsimp only [c]
        ring
      _ = 0 := by rw [← hrot, ← horig, sub_self]
  have hc := eq_zero_of_sum_monomial_rootsMul (nonzero_of_exponent_gt_one L hw)
    (c := c) fun k' _ => hzero (rootsMul m k' w) (rootsMul_mem L k' hw)
      ((kummerMap_rootsMul m k' w).trans hzw)
  exact (sub_eq_zero.mp (hc b hb)).symm

/-! ### A common basis on all open subsets of the polydisc -/

private def characterBasis (b : ι → ℕ) :
    Module.Basis (Fin (Module.finrank ℂ (characterSpace L b))) ℂ (characterSpace L b) := by
  let : Fintype L.A := L.finite_A.fintype
  exact Module.finBasis ℂ (characterSpace L b)

private abbrev BasisIndex := Σ b : ↥(exponents m), Fin (Module.finrank ℂ (characterSpace L b.val))

private def basisFunction (i : BasisIndex L) : E → ℂ :=
  descendMonomial L (characterBasis L i.1.val i.2)

private theorem basisFunction_lift (i : BasisIndex L) (α : L.A) {w : ι → ℂ} (hw : w ∈ D) :
    basisFunction L i (L.lift α w) = monomial i.1.val w * (characterBasis L i.1.val i.2).val α :=
  descendMonomial_lift L (characterBasis L i.1.val i.2) α hw

private theorem exists_coordinate_extension (b : ι → ℕ) :
    ∃ G : (L.A → ℂ) →ₗ[ℂ] Fin (Module.finrank ℂ (characterSpace L b)) → ℂ,
      ∀ u : characterSpace L b, ∀ j, G u.val j = (characterBasis L b).repr u j := by
  obtain ⟨G, hG⟩ := (characterBasis L b).equivFun.toLinearMap.exists_extend
  exact ⟨G, fun u j => congrFun (LinearMap.congr_fun hG u) j⟩

private theorem exists_coefficients (hε : 0 < ε) (hΩ : IsOpen Ω) (hΩε : Ω ⊆ Metric.ball 0 ε)
    {f : E → ℂ} (hf : ∀ t, p t ∈ Ω → IsCoveringAnalyticAt p f t)
    (hb : IsLocallyBoundedOver p Ω f) :
    ∃ a : BasisIndex L → (ι → ℂ) → ℂ, (∀ i, AnalyticOnNhd ℂ (a i) Ω) ∧
      ∀ t, p t ∈ Ω ∩ puncturedPolydisc S ε →
        f t = ∑ i, a i (p t) * basisFunction L i t := by
  classical
  let : Fintype L.A := L.finite_A.fintype
  obtain ⟨h, hd, he, hc⟩ := exists_character_coefficients L hε hΩ hΩε hf hb
  choose G hG using exists_coordinate_extension L
  let a (i : BasisIndex L) (z : ι → ℂ) := G i.1.val (fun α => h α i.1.val z) i.2
  refine ⟨a, ?_, ?_⟩
  · intro i z hz
    have hh : AnalyticAt ℂ (fun z => fun α : L.A => h α i.1.val z) z :=
      analyticAt_pi_iff.2 fun α => analyticAt_of_differentiableOn hΩ (hd α i.1.val) hz
    have hG' := (LinearMap.toContinuousLinearMap (G i.1.val)).analyticAt
      (fun α => h α i.1.val z)
    exact analyticAt_pi_iff.1 (hG'.comp hh) i.2
  · intro t ht
    obtain ⟨α, w, hw, rfl⟩ := L.exists_lift_eq t ht.2
    rw [L.map_lift α w hw] at ht
    rw [he α w hw ht.1, Fintype.sum_sigma, L.map_lift α w hw, ← Finset.sum_attach (exponents m)]
    change (∑ b : ↥(exponents m), monomial b.val w * h α b.val (K w)) = _
    apply Finset.sum_congr rfl
    intro b _
    let u : characterSpace L b.val := ⟨fun α => h α b.val (K w), hc b.val b.property (K w) ht⟩
    have hrepr : (∑ j, (characterBasis L b.val).repr u j *
        (characterBasis L b.val j).val α) = h α b.val (K w) := by
      simpa only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
        using congrArg (fun u' : characterSpace L b.val => u'.val α)
          ((characterBasis L b.val).sum_repr u)
    rw [← hrepr, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [basisFunction_lift _ _ _ hw]
    change _ = G b.val u.val j * _
    rw [hG b.val u j]
    ring

private theorem coefficients_zero_at {a : BasisIndex L → (ι → ℂ) → ℂ} {z : ι → ℂ}
    (hz : z ∈ puncturedPolydisc S ε)
    (hzero : ∀ t, p t = z → ∑ i, a i z * basisFunction L i t = 0) :
    ∀ i, a i z = 0 := by
  classical
  obtain ⟨w, hw, hwz⟩ := exists_preimage L hz
  let u (b : ↥(exponents m)) : characterSpace L b.val :=
    ∑ j, a ⟨b, j⟩ z • characterBasis L b.val j
  have hu (b : ↥(exponents m)) : u b = 0 := by
    ext α
    let c (b' : ι → ℕ) := if hb : b' ∈ exponents m then (u ⟨b', hb⟩).val α else 0
    change (u b).val α = 0
    have hc : c b.val = (u b).val α := by simp [c, b.property]
    rw [← hc]
    apply eq_zero_of_sum_monomial_rootsMul (nonzero_of_exponent_gt_one L hw) (c := c) ?_ b.val
      b.property
    intro k _
    let v := rootsMul m k w
    have hv : v ∈ D := rootsMul_mem L k hw
    have hvz : K v = z := (kummerMap_rootsMul m k w).trans hwz
    have h := hzero (L.lift α v) ((L.map_lift α v hv).trans hvz)
    rw [Fintype.sum_sigma] at h
    rw [← Finset.sum_attach (exponents m)]
    refine Eq.trans ?_ h
    rw [Finset.univ_eq_attach]
    apply Finset.sum_congr rfl
    intro b' _
    simp only [c, dite_eq_left b'.property, basisFunction_lift L _ α hv]
    change monomial b'.val v * (u b').val α = _
    simp only [u, Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rintro ⟨b, j⟩
  have h := congrArg (fun u' => (characterBasis L b.val).repr u' j) (hu b)
  simpa only [u, Module.Basis.repr_sum_self, Finsupp.coe_zero, LinearEquiv.map_zero, Pi.zero_apply]
    using h

end KummerLifts

private theorem eqOn_zero_of_forall_ne_zero {Ω : Set (ι → ℂ)} (hΩ : IsOpen Ω)
    {g : (ι → ℂ) → ℂ} (hg : ContinuousOn g Ω)
    (h : ∀ z ∈ Ω, (∀ i ∈ S, z i ≠ 0) → g z = 0) : EqOn g 0 Ω := by
  induction S using Finset.induction_on generalizing Ω with
  | empty => exact fun z hz => h z hz (by simp)
  | insert i s hi ih =>
    apply eqOn_of_coord_ne_zero hΩ i hg continuousOn_const
    intro z hz hzi
    let U := Ω ∩ {v : ι → ℂ | v i ≠ 0}
    have hU : IsOpen U := hΩ.inter (isOpen_ne_fun (continuous_apply i) continuous_const)
    have hEq : EqOn g 0 U :=
      ih hU (hg.mono inter_subset_left) fun v hv hvs =>
        h v hv.1 (fun j hj => (Finset.mem_insert.mp hj).elim (fun hj => hj ▸ hv.2) (hvs j))
    exact hEq ⟨hz, hzi⟩

/-- For a finite covering of a punctured polydisc there are finitely many holomorphic, bounded
functions on the covering which form a basis for the locally bounded holomorphic functions over
each open subset of the full polydisc. The coefficients are holomorphic on that open subset. -/
theorem exists_bounded_covering_basis (hε : 0 < ε) (hp : Continuous p)
    (himage : ∀ t, p t ∈ puncturedPolydisc S ε)
    (hcov : IsCoveringMapOn p (puncturedPolydisc S ε)) (hfin : ∀ z, (p ⁻¹' {z}).Finite) :
    ∃ (d : ℕ) (e : Fin d → E → ℂ),
      (∀ i t, IsCoveringAnalyticAt p (e i) t) ∧ (∀ i, ∃ C : ℝ, ∀ t, ‖e i t‖ ≤ C) ∧
      ∀ Ω ⊆ Metric.ball 0 ε, IsOpen Ω →
        (∀ f : E → ℂ, (∀ t, p t ∈ Ω → IsCoveringAnalyticAt p f t) →
          IsLocallyBoundedOver p Ω f →
          ∃ a : Fin d → (ι → ℂ) → ℂ, (∀ i, AnalyticOnNhd ℂ (a i) Ω) ∧
            ∀ t, p t ∈ Ω → f t = ∑ i, a i (p t) * e i t) ∧
        ∀ a : Fin d → (ι → ℂ) → ℂ, (∀ i, AnalyticOnNhd ℂ (a i) Ω) →
          (∀ t, p t ∈ Ω → ∑ i, a i (p t) * e i t = 0) →
          ∀ i, EqOn (a i) 0 Ω := by
  obtain ⟨L⟩ := nonempty_kummerLifts hε hcov hfin
  let d := Fintype.card (KummerLifts.BasisIndex L)
  let q : KummerLifts.BasisIndex L ≃ Fin d := Fintype.equivFin _
  let e (i : Fin d) := L.basisFunction (q.symm i)
  refine ⟨d, e, (fun i t => L.isCoveringAnalyticAt_descendMonomial hp _ (himage t)),
    (fun i => ?_), fun Ω hΩε hΩ => ⟨?_, ?_⟩⟩
  · obtain ⟨C, hC⟩ := L.exists_bound_descendMonomial (L.characterBasis (q.symm i).1.val (q.symm i).2)
    exact ⟨C, fun t => hC t (himage t)⟩
  · intro f hf hb
    obtain ⟨a, ha, he⟩ := L.exists_coefficients hε hΩ hΩε hf hb
    refine ⟨fun i => a (q.symm i), fun i => ha (q.symm i), fun t ht => ?_⟩
    rw [he t ⟨ht, himage t⟩]
    exact (q.symm.sum_comp (fun i => a i (p t) * L.basisFunction i t)).symm
  · intro a ha hzero i
    apply eqOn_zero_of_forall_ne_zero (S := S) hΩ (ha i).continuousOn
    intro z hz hne
    have hball : ∀ j, ‖z j‖ < ε := by
      simpa only [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hε] using hΩε hz
    have hcoeff := L.coefficients_zero_at (a := fun j => a (q j)) ⟨hball, hne⟩ (fun t ht => ?_)
      (q.symm i)
    rwa [q.apply_symm_apply] at hcoeff
    have h := hzero t (ht.symm ▸ hz)
    rw [ht] at h
    rw [← q.sum_comp (fun i => a i z * e i t)] at h
    simpa only [e, q.symm_apply_apply] using h

end Langlands.Analysis.SeveralComplex

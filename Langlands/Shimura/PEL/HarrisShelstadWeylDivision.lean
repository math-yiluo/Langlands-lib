import Langlands.LinearAlgebra.GMFamilySmoothDivision
import Langlands.Shimura.PEL.HarrisShelstadCartanReduction
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! # Smooth division at the collision walls of an elliptic Harris Cartan -/

noncomputable section

open Algebra Filter MeasureTheory MeasureTheory.Measure NumberField
open scoped Classical ContDiff Topology

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

open private diagonalPoint diagonalPoint_matrix diagonalPoint_multiplier charpoly_roots_diagonal
  from Langlands.Shimura.PEL.HarrisShelstadCartanReduction
open Langlands.GMFamily (imaginaryFactor imaginaryFactor_eq_zero smooth_factor_hyperplanes)

section CollisionForms

variable {I : Type*} [Fintype I] {n : ℕ}

local notation "Angles" => (I × Fin n → ℝ)
local notation "Root" => (I × Fin n × Fin n)

/-- The positive roots of the diagonal centralizer, indexed by pairs of
equal diagonal entries in increasing coordinate order. -/
def harrisCollisionRoots (d : I → Fin n → ℂ) : Finset Root :=
  Finset.univ.filter fun r => r.2.1 < r.2.2 ∧ d r.1 r.2.1 = d r.1 r.2.2

/-- The coordinate difference associated to an ordered pair of entries. -/
def harrisCollisionForm (r : Root) : Angles →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I × Fin n => ℝ) (r.1, r.2.2) -
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I × Fin n => ℝ) (r.1, r.2.1)

/-- The product of the linear imaginary-root factors that vanish at the
diagonal point with entries `d`. -/
def harrisCollisionProduct (d : I → Fin n → ℂ) (x : Angles) : ℂ :=
  ∏ r ∈ harrisCollisionRoots d, imaginaryFactor (harrisCollisionForm r) x

omit [Fintype I] in
private theorem collisionForm_ne_zero_direction {r : Root} (hr : r.2.1 < r.2.2) :
    harrisCollisionForm r (fun a => (a.2.val : ℝ)) ≠ 0 := by
  change (r.2.2.val : ℝ) - (r.2.1.val : ℝ) ≠ 0
  exact sub_ne_zero.mpr (by exact_mod_cast (ne_of_gt hr : r.2.2.val ≠ r.2.1.val))

private theorem collisionForm_separates {r s : Root} (hr : r.2.1 < r.2.2)
    (hs : s.2.1 < s.2.2) (hrs : r ≠ s) :
    ∃ x, harrisCollisionForm r x = 0 ∧ harrisCollisionForm s x ≠ 0 := by
  rcases r with ⟨τ, i, j⟩
  rcases s with ⟨υ, k, l⟩
  have hkl : (υ, k) ≠ (υ, l) := fun h => (ne_of_lt hs) (congrArg Prod.snd h)
  have hex : ∃ a : I × Fin n, (a = (υ, k) ∨ a = (υ, l)) ∧ a ≠ (τ, i) ∧ a ≠ (τ, j) := by
    by_contra! h
    have hk : (υ, k) = (τ, i) ∨ (υ, k) = (τ, j) :=
      or_iff_not_imp_left.mpr (h (υ, k) (Or.inl rfl))
    have hl : (υ, l) = (τ, i) ∨ (υ, l) = (τ, j) :=
      or_iff_not_imp_left.mpr (h (υ, l) (Or.inr rfl))
    simp only [Prod.mk.injEq] at hk hl hrs hkl
    grind
  obtain ⟨a, ha, hi, hj⟩ := hex
  refine ⟨Pi.single a 1, ?_, ?_⟩
  · simp [harrisCollisionForm, Pi.single_eq_of_ne hi.symm, Pi.single_eq_of_ne hj.symm]
  · rcases ha with rfl | rfl
    · simp [harrisCollisionForm, Pi.single_eq_of_ne hkl.symm]
    · simp [harrisCollisionForm, Pi.single_eq_of_ne hkl]

private theorem harrisCollisionProduct_ne_zero_direction (d : I → Fin n → ℂ) :
    harrisCollisionProduct d (fun a => (a.2.val : ℝ)) ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro r hr
  exact mt imaginaryFactor_eq_zero.mp
    (collisionForm_ne_zero_direction (Finset.mem_filter.mp hr).2.1)

private theorem harrisCollisionProduct_smul (d : I → Fin n → ℂ) (t : ℝ) (x : Angles) :
    harrisCollisionProduct d (t • x) =
      (t : ℂ) ^ (harrisCollisionRoots d).card * harrisCollisionProduct d x := by
  unfold harrisCollisionProduct
  calc
    _ = ∏ r ∈ harrisCollisionRoots d, (t : ℂ) * imaginaryFactor (harrisCollisionForm r) x := by
      apply Finset.prod_congr rfl
      intro r _
      simp only [imaginaryFactor, map_smul, smul_eq_mul, Complex.ofReal_mul]
      ring
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const]

private theorem iteratedDeriv_pow_smul_at_zero {m : ℕ} {u : ℝ → ℂ}
    (hu : ContDiff ℝ m u) :
    iteratedDeriv m (fun t : ℝ => t ^ m • u t) 0 = (m.factorial : ℝ) • u 0 := by
  have hp : ContDiff ℝ m (fun t : ℝ => t ^ m) := by fun_prop
  have h := iteratedDerivWithin_smul (s := Set.univ) (x := (0 : ℝ)) (n := m)
    (Set.mem_univ _) uniqueDiffOn_univ hp.contDiffAt.contDiffWithinAt hu.contDiffAt.contDiffWithinAt
  simp only [iteratedDerivWithin_univ] at h
  change iteratedDeriv m (fun t : ℝ => t ^ m • u t) 0 = _ at h
  rw [h, Finset.sum_eq_single m]
  · simp only [iteratedDeriv_fun_pow_zero, ite_true, Nat.choose_self, one_nsmul,
      Nat.sub_self, iteratedDeriv_zero]
  · intro j _ hj
    simp only [iteratedDeriv_fun_pow_zero, ite_eq_right hj, Nat.cast_zero, zero_smul, smul_zero]
  · simp

private theorem exists_smooth_collision_quotient (d : I → Fin n → ℂ)
    {N : Angles → ℂ} (hN : ContDiff ℝ ∞ N)
    (hwall : ∀ r ∈ harrisCollisionRoots d, ∀ x, harrisCollisionForm r x = 0 → N x = 0) :
    ∃ U : Angles → ℂ, ContDiff ℝ ∞ U ∧
      (∀ x, N x = harrisCollisionProduct d x * U x) ∧
      iteratedDeriv (harrisCollisionRoots d).card
        (fun t : ℝ => N (t • (fun a => (a.2.val : ℝ)))) 0 =
        ((harrisCollisionRoots d).card.factorial : ℂ) *
          harrisCollisionProduct d (fun a => (a.2.val : ℝ)) * U 0 := by
  have hord (r) (hr : r ∈ harrisCollisionRoots d) : r.2.1 < r.2.2 :=
    (Finset.mem_filter.mp hr).2.1
  obtain ⟨U, hU, hmul⟩ := smooth_factor_hyperplanes (harrisCollisionRoots d) harrisCollisionForm
    (fun r hr hz => collisionForm_ne_zero_direction (hord r hr) (by rw [hz]; rfl))
    (fun r hr s hs hne => collisionForm_separates (hord r hr) (hord s hs) hne) hN hwall
  change ∀ x, N x = harrisCollisionProduct d x * U x at hmul
  refine ⟨U, hU, hmul, ?_⟩
  let v : Angles := fun a => (a.2.val : ℝ)
  let m := (harrisCollisionRoots d).card
  let u (t : ℝ) := harrisCollisionProduct d v * U (t • v)
  have hu : ContDiff ℝ m u := by
    have h : ContDiff ℝ ∞ u :=
      contDiff_const.mul (hU.comp (contDiff_id.smul contDiff_const))
    exact h.of_le (by simp)
  have hline : (fun t : ℝ => N (t • v)) = fun t : ℝ => t ^ m • u t := by
    funext t
    rw [hmul (t • v), harrisCollisionProduct_smul]
    simp [u, m, Complex.real_smul, mul_assoc]
  change iteratedDeriv m (fun t : ℝ => N (t • v)) 0 = (m.factorial : ℂ) *
    harrisCollisionProduct d v * U 0
  rw [hline, iteratedDeriv_pow_smul_at_zero hu]
  simp [u, Complex.real_smul, mul_assoc]

end CollisionForms

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "I" => (E →+* ℝ)
local notation "Angles" => (I × Fin n → ℝ)
local notation "P" => pointMatrices D C

private def angularEntries (d : I → Fin n → ℂ) (x : Angles) (τ : I) (i : Fin n) : ℂ :=
  d τ i * Complex.exp ((x (τ, i) : ℂ) * Complex.I)

omit [NumberField E] [IsTotallyReal E] in
private theorem normSq_angularEntries (c : ℝˣ) {d : I → Fin n → ℂ}
    (hd : ∀ τ i, Complex.normSq (d τ i) = (c : ℝ)) (x : Angles) (τ : I) (i : Fin n) :
    Complex.normSq (angularEntries d x τ i) = (c : ℝ) := by
  rw [angularEntries, map_mul, hd, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
  simp

/-- The diagonal real point in fixed-multiplier angular coordinates
centered at the diagonal tuple `d`. -/
def harrisAngularDiagonalPoint (c : ℝˣ) (d : I → Fin n → ℂ)
    (hd : ∀ τ i, Complex.normSq (d τ i) = (c : ℝ)) (x : Angles) : G :=
  diagonalPoint D C c (angularEntries d x) (normSq_angularEntries c hd x)

theorem isElliptic_harrisAngularDiagonalPoint (c : ℝˣ) (d : I → Fin n → ℂ)
    (hd : ∀ τ i, Complex.normSq (d τ i) = (c : ℝ)) (x : Angles) :
    IsElliptic D C (harrisAngularDiagonalPoint D C c d hd x) := by
  intro τ z hz
  rw [harrisAngularDiagonalPoint, diagonalPoint_matrix, charpoly_roots_diagonal,
    Multiset.mem_coe, List.mem_ofFn] at hz
  obtain ⟨i, rfl⟩ := hz
  rw [harrisAngularDiagonalPoint, diagonalPoint_multiplier]
  exact normSq_angularEntries c hd x τ i

private theorem harrisCollisionProduct_ne_zero_of_regular (c : ℝˣ) (d : I → Fin n → ℂ)
    (hd : ∀ τ i, Complex.normSq (d τ i) = (c : ℝ)) (x : Angles)
    (h : IsRegularSemisimple D C (harrisAngularDiagonalPoint D C c d hd x)) :
    harrisCollisionProduct d x ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  rintro ⟨τ, i, j⟩ hr hz
  obtain ⟨hij, hdij⟩ := (Finset.mem_filter.mp hr).2
  have hx := imaginaryFactor_eq_zero.mp hz
  change x (τ, j) - x (τ, i) = 0 at hx
  have hinj : Function.Injective (angularEntries d x τ) := by
    simpa only [harrisAngularDiagonalPoint, diagonalPoint_matrix,
      charpoly_roots_diagonal, Multiset.coe_nodup, List.nodup_ofFn] using h τ
  apply hij.ne
  apply hinj
  simp only [angularEntries, hdij, sub_eq_zero.mp hx]

private theorem normSq_diagonalEntries {γ : G} {d : I → Fin n → ℂ}
    (hγ : ∀ τ, P γ τ = Matrix.diagonal (d τ)) (hell : IsElliptic D C γ) (τ : I) (i : Fin n) :
    Complex.normSq (d τ i) = (multiplier σ γ : ℝ) := by
  apply hell τ
  rw [hγ τ, charpoly_roots_diagonal, Multiset.mem_coe, List.mem_ofFn]
  exact ⟨i, rfl⟩

private theorem tendsto_angularParameters [Module.Finite ℚ A]
    (c : ℝˣ) {γ₀ : G} {γ : ℕ → G} (hγ : Tendsto γ atTop (𝓝 γ₀))
    (d₀ : I → Fin n → ℂ) (hd₀ : ∀ τ i, Complex.normSq (d₀ τ i) = (c : ℝ))
    (d : ℕ → I → Fin n → ℂ) (hd : ∀ k τ i, Complex.normSq (d k τ i) = (c : ℝ))
    (hdiag₀ : ∀ τ, P γ₀ τ = Matrix.diagonal (d₀ τ))
    (hdiag : ∀ k τ, P (γ k) τ = Matrix.diagonal (d k τ)) :
    ∃ x : ℕ → Angles, Tendsto x atTop (𝓝 0) ∧
      ∀ k, harrisAngularDiagonalPoint D C c d₀ hd₀ (x k) = γ k := by
  let x (k : ℕ) (a : I × Fin n) := Complex.arg (d k a.1 a.2 / d₀ a.1 a.2)
  have hne (τ : I) (i : Fin n) : d₀ τ i ≠ 0 := by
    intro h
    exact c.ne_zero (by rw [← hd₀ τ i, h, map_zero])
  refine ⟨x, tendsto_pi_nhds.mpr ?_, fun k => ?_⟩
  · intro ⟨τ, i⟩
    have he : Continuous (fun g : G => P g τ i i) :=
      ((continuous_apply τ).comp (continuous_pointMatrices D C)).matrix_elem i i
    have ht : Tendsto (fun k => d k τ i) atTop (𝓝 (d₀ τ i)) := by
      simpa only [Function.comp_def, hdiag, hdiag₀, Matrix.diagonal_apply_eq] using
        (he.tendsto γ₀).comp hγ
    have hr : Tendsto (fun k => d k τ i / d₀ τ i) atTop (𝓝 (1 : ℂ)) := by
      simpa only [div_self (hne τ i)] using ht.div_const (d₀ τ i)
    simpa only [x, Pi.zero_apply, Function.comp_def, Complex.arg_one] using
      (Complex.continuousAt_arg Complex.one_mem_slitPlane).tendsto.comp hr
  · apply pointMatrices_injective D C
    funext τ
    rw [harrisAngularDiagonalPoint, diagonalPoint_matrix, hdiag]
    congr 1
    funext i
    let z := d k τ i / d₀ τ i
    have hz : ‖z‖ = 1 := by
      have hs : ‖z‖ ^ 2 = 1 := by
        rw [Complex.sq_norm, show z = d k τ i / d₀ τ i from rfl, Complex.normSq_div,
          hd, hd₀, div_self c.ne_zero]
      nlinarith [norm_nonneg z]
    have hexp : Complex.exp ((z.arg : ℂ) * Complex.I) = z := by
      simpa only [hz, Complex.ofReal_one, one_mul] using Complex.norm_mul_exp_arg_mul_I z
    change d₀ τ i * Complex.exp ((z.arg : ℂ) * Complex.I) = d k τ i
    rw [hexp]
    exact mul_div_cancel₀ _ (hne τ i)

variable [Module.Finite ℚ A]

private abbrev weightedStableOrbitalIntegral {μ : Measure G₁} {γ : G}
    (M : StableClassMeasures D C μ γ) (e : IsElliptic D C γ) (f : G → ℂ) : ℂ :=
  (((M.compactForm e).measure Set.univ).toReal : ℂ) * stableOrbitalIntegral D C M f

omit [Module.Finite ℚ A]

/-- The local analytic input for the elliptic limit. After the linear
collision factors are included, the regular volume-weighted stable
orbital integral has a smooth numerator with the stated singular jet. -/
def HarrisShelstadWeylNumeratorStatement : Prop :=
  letI : Module.Finite ℚ A := D.finite_rat
  ∀ (χ : Subgroup.center G →* ℂˣ) (μ : Measure G₁), IsHaarMeasure μ →
  ∀ f : TestFunction σ χ, HasRegularNonEllipticVanishing D C μ f.toFun →
  ∀ γ₀ : G, IsSemisimple D C γ₀ →
  ∀ (e₀ : IsElliptic D C γ₀) (M₀ : StableClassMeasures D C μ γ₀)
    (d : I → Fin n → ℂ) (hd : ∀ τ i, Complex.normSq (d τ i) = (multiplier σ γ₀ : ℝ)),
    (∀ τ, P γ₀ τ = Matrix.diagonal (d τ)) →
    let a (x : Angles) := harrisAngularDiagonalPoint D C (multiplier σ γ₀) d hd x
    ∃ N : Angles → ℂ, ContDiff ℝ ∞ N ∧
      (∀ r ∈ harrisCollisionRoots d, ∀ x, harrisCollisionForm r x = 0 → N x = 0) ∧
      (∀ᶠ x in 𝓝 (0 : Angles), IsRegularSemisimple D C (a x) →
        ∀ S : StableClassMeasures D C μ (a x), N x = harrisCollisionProduct d x *
          weightedStableOrbitalIntegral D C S
            (isElliptic_harrisAngularDiagonalPoint D C (multiplier σ γ₀) d hd x) f.toFun) ∧
      let v : Angles := fun a => (a.2.val : ℝ)
      let m := (harrisCollisionRoots d).card
      iteratedDeriv m (fun t : ℝ => N (t • v)) 0 =
        (m.factorial : ℂ) * harrisCollisionProduct d v *
          (compactFormSign D C γ₀ * weightedStableOrbitalIntegral D C M₀ e₀ f.toFun)

/-- Smooth division and the singular jet give the diagonal elliptic limit. -/
def HarrisShelstadWeylNumeratorReductionStatement : Prop :=
  HarrisShelstadWeylNumeratorStatement D C → HarrisShelstadDiagonalEllipticLimitStatement D C

set_option maxHeartbeats 1000000 in
theorem harrisShelstadEllipticLimit_of_weylNumerator :
    HarrisShelstadWeylNumeratorReductionStatement D C := by
  let : Module.Finite ℚ A := D.finite_rat
  intro hnum χ μ hμ f hvan γ₀ hss e₀ M₀ γ hreg hell packages hν hγ hdiag₀ hdiag
  choose d₀ hd₀ using hdiag₀
  choose d hd using hdiag
  let c := multiplier σ γ₀
  have hn₀ := normSq_diagonalEntries D C hd₀ e₀
  have hn (k : ℕ) : ∀ τ i, Complex.normSq (d k τ i) = (c : ℝ) := by
    intro τ i
    rw [normSq_diagonalEntries D C (hd k) (hell k) τ i, hν k]
  obtain ⟨x, hx, hxγ⟩ := tendsto_angularParameters D C c hγ d₀ hn₀ d hn hd₀ hd
  obtain ⟨N, hN, hw, hregular, hjet⟩ := hnum χ μ hμ f hvan γ₀ hss e₀ M₀ d₀ hn₀ hd₀
  obtain ⟨U, hU, hmul, hderiv⟩ := exists_smooth_collision_quotient d₀ hN hw
  have hval : U 0 = compactFormSign D C γ₀ *
      weightedStableOrbitalIntegral D C M₀ e₀ f.toFun := by
    have hcoeff : ((harrisCollisionRoots d₀).card.factorial : ℂ) *
        harrisCollisionProduct d₀ (fun a => (a.2.val : ℝ)) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
        (harrisCollisionProduct_ne_zero_direction d₀)
    exact mul_left_cancel₀ hcoeff (hderiv.symm.trans hjet)
  have happly (k : ℕ) :
      IsRegularSemisimple D C (harrisAngularDiagonalPoint D C c d₀ hn₀ (x k)) :=
    hxγ k ▸ hreg k
  have hUevent : ∀ᶠ k in atTop,
      weightedStableOrbitalIntegral D C (packages k) (hell k) f.toFun = U (x k) := by
    filter_upwards [hx.eventually hregular] with k hk
    have hk' : ∀ S : StableClassMeasures D C μ (harrisAngularDiagonalPoint D C c d₀ hn₀ (x k)),
        N (x k) = harrisCollisionProduct d₀ (x k) *
          weightedStableOrbitalIntegral D C S
            (isElliptic_harrisAngularDiagonalPoint D C c d₀ hn₀ (x k)) f.toFun :=
      hk (happly k)
    have hNk : N (x k) = harrisCollisionProduct d₀ (x k) *
        weightedStableOrbitalIntegral D C (packages k) (hell k) f.toFun := by
      have htransport {a b : G} (hab : a = b) (ea : IsElliptic D C a)
          (eb : IsElliptic D C b) (S : StableClassMeasures D C μ b)
          (H : ∀ T : StableClassMeasures D C μ a, N (x k) = harrisCollisionProduct d₀ (x k) *
            weightedStableOrbitalIntegral D C T ea f.toFun) :
          N (x k) = harrisCollisionProduct d₀ (x k) *
            weightedStableOrbitalIntegral D C S eb f.toFun := by
        subst b
        exact H S
      exact htransport (hxγ k) _ (hell k) (packages k) hk'
    exact mul_left_cancel₀ (harrisCollisionProduct_ne_zero_of_regular D C c d₀ hn₀ _ (happly k))
      (hNk.symm.trans (hmul (x k)))
  have ht := (hU.continuous.tendsto 0).comp hx
  rw [hval] at ht
  change (fun k => weightedStableOrbitalIntegral D C (packages k) (hell k) f.toFun) =ᶠ[atTop]
    U ∘ x at hUevent
  simpa only [weightedStableOrbitalIntegral, mul_assoc] using ht.congr' hUevent.symm

end Langlands.Shimura.KottwitzReal

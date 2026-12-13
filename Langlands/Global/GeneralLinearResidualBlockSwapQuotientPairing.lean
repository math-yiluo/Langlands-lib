import Langlands.Global.GeneralLinearResidualBlockSwapQuotientContour
import Langlands.Global.GeneralLinearResidualRankOneQuotientGrowth
import Batteries.Tactic.OpenPrivate

/-! # Quotient continuations of finite-dimensional families and the two-block pairing -/

noncomputable section

set_option autoImplicit false
open Filter Set MeasureTheory
open scoped Topology

namespace Langlands.ComplexAnalysis

open Langlands.LocalFactor.Archimedean (HasStripExponentialGrowth)

theorem HasRightStripExponentialGrowth.add {f g : ℂ → ℂ} (hf : HasRightStripExponentialGrowth f) (hg : HasRightStripExponentialGrowth g) :
    HasRightStripExponentialGrowth (f + g) := by
  intro b
  obtain ⟨C, K, T, hC, hK, hf⟩ := hf b
  obtain ⟨D, L, S, hD, hL, hg⟩ := hg b
  refine ⟨C + D, max K L, max T S, add_nonneg hC hD, hK.trans (le_max_left _ _), ?_⟩
  intro s hs ht hw
  have hMax (k : ℝ) (hk : k ≤ max K L) :
      Real.exp (k * |s.im|) ≤ Real.exp (max K L * |s.im|) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hk (abs_nonneg _))
  rw [Pi.add_apply, add_mul]
  exact (norm_add_le _ _).trans (add_le_add
    ((hf s hs ht ((le_max_left _ _).trans hw)).trans
      (mul_le_mul_of_nonneg_left (hMax K (le_max_left _ _)) hC))
    ((hg s hs ht ((le_max_right _ _).trans hw)).trans
      (mul_le_mul_of_nonneg_left (hMax L (le_max_right _ _)) hD)))

/-- The two summands may have different entire denominators. -/
theorem HasRightQuotientGrowth.add {f g : ℂ → ℂ} (hf : HasRightQuotientGrowth f)
    (hg : HasRightQuotientGrowth g) : HasRightQuotientGrowth (f + g) := by
  obtain ⟨G, F, hG, ⟨x, hx⟩, hGs, hF, he⟩ := hf
  obtain ⟨H, P, hH, ⟨y, hy⟩, hHs, hP, he'⟩ := hg
  refine ⟨G * H, H * F + G * P, hG.mul hH, ?_, hGs.mul hHs,
    ((HasRightStripExponentialGrowth.of_strip hHs).mul hF).add
      ((HasRightStripExponentialGrowth.of_strip hGs).mul hP), ?_⟩
  · by_contra! h
    have heq : H =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hG.continuous.continuousAt.eventually_ne hx] with z hz
      exact (mul_eq_zero.mp (h z)).resolve_left hz
    have ha : AnalyticOnNhd ℂ H univ := fun z _ => hH.analyticAt z
    exact hy (congrFun (ha.eq_of_eventuallyEq (fun _ _ => analyticAt_const) heq) y)
  · filter_upwards [he, he'] with z hz hz'
    simp only [Pi.mul_apply, Pi.add_apply] at *
    rw [← hz, ← hz']
    ring

end Langlands.ComplexAnalysis

namespace Langlands.Global.CuspidalPairEisenstein

open Langlands.ComplexAnalysis Langlands.LocalFactor.Archimedean

variable {f g : ℂ → ℂ}

theorem HasRightQuotientContinuation.congr_right (h : HasRightQuotientContinuation f) {σ : ℝ}
    (he : ∀ z : ℂ, σ < z.re → f z = g z) : HasRightQuotientContinuation g := by
  obtain ⟨s, H, hm, heq, hg⟩ := h
  exact ⟨max s σ, H, hm, fun z hz => (heq z ((le_max_left _ _).trans_lt hz)).trans
    (he z ((le_max_right _ _).trans_lt hz)), hg⟩

theorem HasRightQuotientContinuation.analytic_mul (h : HasRightQuotientContinuation f)
    (ha : ∀ z, AnalyticAt ℂ g z) (hg : HasRightStripExponentialGrowth g) :
    HasRightQuotientContinuation (g * f) := by
  obtain ⟨s, H, hm, heq, G, F, hG, hn, hGs, hF, he⟩ := h
  refine ⟨s, g * H, fun z => (ha z).meromorphicAt.mul (hm z),
    fun z hz => by simp [heq z hz], G, g * F, hG, hn, hGs, hg.mul hF, ?_⟩
  filter_upwards [he] with z hz
  simp only [Pi.mul_apply] at hz ⊢
  rw [← hz, mul_left_comm]

theorem HasRightQuotientContinuation.exp_mul (h : HasRightQuotientContinuation f) (c : ℂ) :
    HasRightQuotientContinuation ((fun z => Complex.exp (-(z * c))) * f) := by
  apply h.analytic_mul (fun _ => (analyticAt_id.mul analyticAt_const).neg.cexp')
  intro b
  refine ⟨Real.exp (b * |c.re|), |c.im|, 0, (Real.exp_pos _).le, abs_nonneg _,
    fun z hz hb _ => ?_⟩
  change ‖Complex.exp (-(z * c))‖ ≤ _
  rw [Complex.norm_exp, ← Real.exp_add, Real.exp_le_exp, Complex.neg_re, Complex.mul_re]
  have h₁ := mul_le_mul_of_nonneg_left (neg_le_abs c.re) hz
  have h₂ := mul_le_mul_of_nonneg_right hb (abs_nonneg c.re)
  have h₃ := le_abs_self (z.im * c.im)
  rw [abs_mul] at h₃
  linarith

/-- Scalar functions admitting quotient continuation from some right half-plane. -/
def rightQuotientContinuations : Submodule ℂ (ℂ → ℂ) where
  carrier := {f | HasRightQuotientContinuation f}
  zero_mem' := by
    refine ⟨0, fun _ => 0, fun z => MeromorphicAt.const 0 z, fun _ _ => rfl,
      fun _ => 1, fun _ => 0, differentiable_const _, ⟨0, one_ne_zero⟩,
      HasStripExponentialGrowth.const _,
      HasRightStripExponentialGrowth.of_strip (HasStripExponentialGrowth.const _), ?_⟩
    exact Eventually.of_forall fun z => mul_zero _
  add_mem' := by
    rintro f g ⟨s, M, hm, he, hM⟩ ⟨t, N, hn, he', hN⟩
    refine ⟨max s t, M + N, fun z => (hm z).add (hn z), fun z hz => ?_, hM.add hN⟩
    exact congrArg₂ (· + ·) (he z ((le_max_left _ _).trans_lt hz))
      (he' z ((le_max_right _ _).trans_lt hz))
  smul_mem' := by
    intro c f hf
    exact HasRightQuotientContinuation.analytic_mul hf (fun _ => analyticAt_const)
      (HasRightStripExponentialGrowth.of_strip (HasStripExponentialGrowth.const c))

/-- Finite-dimensional tests need only a separating family of quotient continuations. -/
theorem HasRightQuotientContinuation.of_separating {W X : Type*} [AddCommGroup W]
    [Module ℂ W] [FiniteDimensional ℂ W] (e : X → Module.Dual ℂ W)
    (hsep : ∀ w : W, (∀ x, e x w = 0) → w = 0) {v : ℂ → W}
    (hx : ∀ x, HasRightQuotientContinuation (fun z => e x (v z))) (ℓ : Module.Dual ℂ W) :
    HasRightQuotientContinuation (fun z => ℓ (v z)) := by
  obtain ⟨m, x, a, rfl⟩ := exists_sum_eq_of_separating e hsep ℓ
  have hsum : (∑ j, a j • (fun z => e (x j) (v z))) ∈ rightQuotientContinuations :=
    Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (hx (x j)))
  change (fun z => (∑ j, a j • e (x j)) (v z)) ∈ rightQuotientContinuations
  convert hsum using 1
  ext z
  simp [LinearMap.sum_apply]

/-- Weighted integrals on a finite-dimensional span inherit quotient continuation
without uniformity assumptions on the separate denominators. -/
theorem HasRightQuotientContinuation.integral {X Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) (x : Y → X) (a : Y → ℂ) (v : ℂ → X → ℂ) (s : ℝ)
    (W : Submodule ℂ (X → ℂ)) [FiniteDimensional ℂ W]
    (hv : ∀ z : ℂ, s < z.re → v z ∈ W)
    (hint : ∀ w : W, Integrable (fun y => w.val (x y) * a y) μ)
    (hx : ∀ p : X, HasRightQuotientContinuation (fun z => v z p)) :
    HasRightQuotientContinuation (fun z => ∫ y, v z (x y) * a y ∂μ) := by
  classical
  let e (p : X) : Module.Dual ℂ W := (LinearMap.proj p).comp W.subtype
  have hsep (w : W) (hw : ∀ p, e p w = 0) : w = 0 := Subtype.ext (funext hw)
  let u (z : ℂ) : W := if hz : s < z.re then ⟨v z, hv z hz⟩ else 0
  have he (p : X) : HasRightQuotientContinuation (fun z => e p (u z)) :=
    (hx p).congr_right (σ := s) fun z hz => by simp [u, hz, e]
  let L : Module.Dual ℂ W :=
    { toFun := fun w => ∫ y, w.val (x y) * a y ∂μ
      map_add' := fun f g => by
        simpa only [Submodule.coe_add, Pi.add_apply, add_mul] using integral_add (hint f) (hint g)
      map_smul' := fun c f => by
        simp only [RingHom.id_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc,
          integral_const_mul] }
  exact (HasRightQuotientContinuation.of_separating e hsep he L).congr_right (σ := s)
    fun z hz => by simp [u, hz, L]

end Langlands.Global.CuspidalPairEisenstein

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj ComplexConjugate

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000

namespace Langlands.Global.GeneralLinearResidual

open GroupScheme GroupScheme.GeneralLinear AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions
open CuspidalPairEisenstein AdelicBlockEisensteinGeometry
open GeneralLinearStandardFamily (family blockIndex isIwasawaCompact_p_blockIndex)

variable (F : Type) [Field F] [NumberField F] (r t : ℕ)

local notation "N" => (r + t + 2)
local notation "B" => blockShape r t
local notation "C" => blockSwapTargetShape r t
local notation "𝕜" => CommRingCat.of F
local notation "G" => groupScheme (Fin N) 𝕜
local notation "A" => AdelicGroupPoints F G
local notation "K" => standardCompactPoints F N
local notation "Kinf" => Subgroup.comap (ContinuousMonoidHom.toMonoidHom (ofInfinite F G)) K
local notation "fam" => family F N
local notation "I" => blockIndex F N B
local notation "J" => blockIndex F N C
local notation "M" => StandardParabolicFamily.M (family F N) J
local notation "Q₁" => NormOneRationalQuotient F M
local notation "dM" => normOneRationalQuotientHaarMeasure F M
local notation "dK" => compactHaarProbability F G K
  (IsIwasawaCompact.isCompact (isIwasawaCompact_p_blockIndex F N C))
local notation "O" => blockSwapIntertwiningOperatorOnLine F r t

private local instance : IsAffine (G).X.left := isAffine_groupScheme (Fin N) 𝕜
private local instance : IsAffineHom (G).X.hom := isAffineHom_groupScheme (n := Fin N) (R := 𝕜)
private local instance : Smooth (G).X.hom := smoothStatement (Fin N) 𝕜
private local instance : LocallyOfFiniteType (G).X.hom := inferInstance
private local instance : Mono (fam).i.hom.hom.left := (fam).maximalSplit.isSplitSubtorus.mono

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

open private compactLeviPoint from Langlands.Global.GeneralLinearResidualBlockSwapCompactPairing

local notation "W" => blockSwapIntertwiningLineSpan F r t

set_option maxHeartbeats 2600000 in
/-- The compact-averaged pairing inherits the quotient condition from the
pointwise continuations of the standard integral. -/
theorem blockSwapCompactLeviPairingOnLine_hasRightQuotientContinuation
    [CompactSpace (AdeleQuotient F)] [Fintype (relativeWeylGroup (fam).i)] {d nρ : ℕ}
    (rho : MatrixRepresentation G (Fin nρ)) (hN : 0 < nρ)
    (hsmooth : SmoothOfRelativeDimension d (G).X.hom) (hρ : IsClosedSubgroup rho)
    {T : Automorphic.CuspidalOperatorRealization F r}
    {T' : Automorphic.CuspidalOperatorRealization F t}
    {φ : AdelicGL F N → ℂ} {test : A → ℂ} (hsec : IsSection T T' φ)
    (hφ : (fam).IsAutomorphicOn hsmooth Kinf rho I (blockSwapSchemeSection F r t φ))
    (hψ : (fam).IsAutomorphicOn hsmooth Kinf rho J test)
    (hψcusp : (fam).IsCuspidalAlong J test)
    (hp : ∀ g : A, HasRightQuotientContinuation (fun z => blockSwapStandardIntegral F r t
      (blockSwapSchemeSection F r t φ) (z • lineParameter F r t) g)) :
    HasRightQuotientContinuation (blockSwapCompactLeviPairingOnLine F r t φ test) := by
  let : IsFiniteMeasure dM :=
    connectedReductiveFiniteVolume F M ((fam).isCompatible J).levi.isConnectedReductive
  obtain ⟨a, ha⟩ :=
    exists_integrable_blockSwapCompactLeviPairingIntegrand F r t rho hN hsmooth hρ hφ hψ hψcusp
  obtain ⟨b, hb⟩ := exists_finiteDimensional_blockSwapIntertwiningLineSpan F r t hsec
  let s := max a b
  let j := blockSwapIntertwiningLineSpan_anti F r t φ (le_max_right a b)
  let : FiniteDimensional ℂ (W φ s) :=
    Module.Finite.of_injective (Submodule.inclusion j) (Submodule.inclusion_injective j)
  let x := compactLeviPoint F r t
  let c (y : K × Q₁) := conj (test (x y))
  have hint (z : ℂ) (hz : s < z.re) : Integrable (fun y => O φ z (x y) * c y) ((dK).prod dM) :=
    ha z ((le_max_left a b).trans_lt hz)
  have hw (w : W φ s) : Integrable (fun y => w.val (x y) * c y) ((dK).prod dM) := by
    refine Submodule.span_induction (p := fun f _ => Integrable (fun y => f (x y) * c y) ((dK).prod dM))
      ?_ ?_ ?_ ?_ w.property
    · rintro _ ⟨⟨z, hz⟩, rfl⟩
      exact hint z hz
    · simp
    · intro f g _ _ hf hg
      exact (hf.add hg).congr (Eventually.of_forall fun y => (add_mul (f (x y)) _ _).symm)
    · intro k f _ hf
      simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc] using hf.const_mul k
  have ho (g : A) : HasRightQuotientContinuation (fun z => O φ z g) := by
    convert (hp g).exp_mul (blockSwapLineTargetHeight F r t g) using 1
    funext z
    exact blockSwapIntertwiningOperatorOnLine_eq_exp_mul F r t φ z g
  have hprod := HasRightQuotientContinuation.integral ((dK).prod dM) x c (O φ) s (W φ s)
    (fun _ hz => blockSwapIntertwiningOperatorOnLine_mem_span F r t hz) hw ho
  exact hprod.congr_right (σ := s) fun z hz => integral_prod _ (hint z hz)

end Langlands.Global.GeneralLinearResidual

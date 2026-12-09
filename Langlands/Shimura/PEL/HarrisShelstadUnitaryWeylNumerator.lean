import Langlands.Shimura.PEL.HarrisShelstadEllipticLimitReduction
import Langlands.Shimura.PEL.HarrisShelstadUnitaryClassMeasures
import Langlands.Shimura.PEL.HarrisShelstadUnitaryCompactForm
import Langlands.Shimura.PEL.HarrisShelstadUnitarySignedSums
import Langlands.Shimura.PEL.HarrisShelstadWeylDivision

/-! # The Harris Weyl numerator from the unitary torus formulas -/

noncomputable section

open Algebra Filter Langlands.RealReductive Langlands.TraceFormula MeasureTheory
  MeasureTheory.Measure NumberField Set Topology
open scoped Classical ContDiff Matrix Matrix.Norms.Operator NNReal

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

open private diagonalPoint_matrix diagonalPoint_multiplier charpoly_roots_diagonal
  from Langlands.Shimura.PEL.HarrisShelstadCartanReduction
open private angularEntries harrisCollisionProduct_smul iteratedDeriv_pow_smul_at_zero
  weightedStableOrbitalIntegral normSq_diagonalEntries tendsto_angularParameters
  from Langlands.Shimura.PEL.HarrisShelstadWeylDivision
open Langlands.GMFamily (imaginaryFactor imaginaryFactor_eq_zero)

section Angles

variable {ι : Type*} [Fintype ι] {n : ℕ}

private theorem eventually_vandermonde_ne_zero (θ₀ : TorusAngles ι n) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0,
      vandermonde ι n (θ₀ + t • fun a => (a.2.val : ℝ)) ≠ 0 := by
  simp only [unitaryVandermonde_ne_zero_iff, Function.Injective, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  refine Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun k =>
    Filter.eventually_all.mpr fun l => ?_
  by_cases hkl : k = l
  · exact Eventually.of_forall fun _ _ => hkl
  have hcircle : Continuous circlePoint := by unfold circlePoint; fun_prop
  by_cases hbase : circlePoint (θ₀ (i, k)) = circlePoint (θ₀ (i, l))
  · have hsmall : ∀ᶠ t : ℝ in 𝓝[≠] 0,
        |t * (k.val : ℝ) - t * (l.val : ℝ)| < 2 * Real.pi := by
      refine nhdsWithin_le_nhds (ContinuousAt.eventually_lt (f := fun t : ℝ =>
        |t * (k.val : ℝ) - t * (l.val : ℝ)|) (g := fun _ => 2 * Real.pi)
        (by fun_prop) continuousAt_const ?_)
      simp [Real.pi_pos]
    have ht : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 := self_mem_nhdsWithin
    filter_upwards [hsmall, ht] with t hs ht heq
    rw [circlePoint_add, circlePoint_add, hbase] at heq
    have he := eq_of_circlePoint_eq
      (mul_left_cancel₀ (Complex.exp_ne_zero _) heq) hs
    exact Fin.ext (by exact_mod_cast mul_left_cancel₀ ht he)
  · have hk : Continuous (fun t : ℝ => circlePoint (θ₀ (i, k) + t * (k.val : ℝ))) :=
      hcircle.comp (by fun_prop)
    have hl : Continuous (fun t : ℝ => circlePoint (θ₀ (i, l) + t * (l.val : ℝ))) :=
      hcircle.comp (by fun_prop)
    have hne := (hk.sub hl).continuousAt.eventually_ne (x := (0 : ℝ)) (y := 0)
      (by simpa using sub_ne_zero.mpr hbase)
    filter_upwards [hne.filter_mono (show 𝓝[≠] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)]
      with t ht heq
    exact (ht (sub_eq_zero.mpr heq)).elim

private theorem value_of_regular_limit (θ₀ : TorusAngles ι n) {F : TorusAngles ι n → ℂ}
    (hF : Continuous F) {b : ℂ}
    (hlim : ∀ ε > (0 : ℝ), ∃ δ > 0, ∀ θ, dist θ θ₀ < δ →
      vandermonde ι n θ ≠ 0 → dist (F θ) b < ε) : F θ₀ = b := by
  let line (t : ℝ) : TorusAngles ι n := θ₀ + t • fun a => (a.2.val : ℝ)
  have hline : Tendsto line (𝓝[≠] (0 : ℝ)) (𝓝 θ₀) := by
    have h : Continuous line := by dsimp [line]; fun_prop
    have h₀ : line 0 = θ₀ := by simp [line]
    rw [← h₀]
    exact h.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique (hF.continuousAt.tendsto.comp hline) (Metric.tendsto_nhds.mpr ?_)
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hlim ε hε
  filter_upwards [Metric.tendsto_nhds.mp hline δ hδ, eventually_vandermonde_ne_zero θ₀]
    with t ht hreg
  exact h (line t) ht hreg

private theorem contDiff_harrisCollisionProduct (d : ι → Fin n → ℂ) :
    ContDiff ℝ ∞ (harrisCollisionProduct d) := by
  refine contDiff_prod fun r _ => ?_
  exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (harrisCollisionForm r).contDiff)

private theorem collisionProduct_jet (d : ι → Fin n → ℂ) (v : TorusAngles ι n)
    {B : TorusAngles ι n → ℂ} (hB : ContDiff ℝ ∞ B) :
    let m := (harrisCollisionRoots d).card
    iteratedDeriv m (fun t : ℝ => harrisCollisionProduct d (t • v) * B (t • v)) 0 =
      (m.factorial : ℂ) * harrisCollisionProduct d v * B 0 := by
  let m := (harrisCollisionRoots d).card
  let b (t : ℝ) := harrisCollisionProduct d v * B (t • v)
  have hb : ContDiff ℝ m b :=
    (contDiff_const.mul (hB.comp (contDiff_id.smul contDiff_const))).of_le (by simp)
  have hline : (fun t : ℝ => harrisCollisionProduct d (t • v) * B (t • v)) =
      fun t : ℝ => t ^ m • b t := by
    funext t
    rw [harrisCollisionProduct_smul]
    simp [b, m, Complex.real_smul, mul_assoc]
  change iteratedDeriv m (fun t : ℝ => harrisCollisionProduct d (t • v) * B (t • v)) 0 =
    (m.factorial : ℂ) * harrisCollisionProduct d v * B 0
  rw [hline, iteratedDeriv_pow_smul_at_zero hb]
  simp [b, Complex.real_smul, mul_assoc]

end Angles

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
local notation "p" => harrisSignature n C.distinguished
local notation "P" => pointMatrices D C
local notation "Angles" => TorusAngles I n

private theorem inverse_chart_torusPoint_eq {γ : G} {θ : Angles}
    (hγ : ∀ τ, P (normalized σ γ).val τ = Matrix.diagonal fun k => circlePoint (θ (τ, k))) :
    ((D.harrisNormOneGroupChart C).symm (torusPoint I n p θ) : G₁) = normalized σ γ := by
  apply Subtype.ext
  apply pointMatrices_injective D C
  funext τ
  rw [pointMatrices_harrisUnitaryChart_symm, hγ]
  rfl

section WeightedComparison

variable [Module.Finite ℚ A]

private theorem regular_weightedIntegral_eq {χ : Subgroup.center G →* ℂˣ}
    (μ : Measure G₁) [IsHaarMeasure μ] {γ₀ γ : G} (f : TestFunction σ χ)
    (hs : scale σ γ = scale σ γ₀) (hreg : IsRegularSemisimple D C γ) (he : IsElliptic D C γ)
    {θ θ₀ : Angles} (hθ : vandermonde I n θ ≠ 0)
    (hdiag : ∀ τ, P (normalized σ γ).val τ = Matrix.diagonal fun k => circlePoint (θ (τ, k)))
    (S : StableClassMeasures D C μ γ) {c : ℝ} (hc : 0 < c)
    (M : Langlands.RealReductive.StableClassMeasures I n p (unitaryAmbientMeasure D C μ)
      (torusPoint I n p θ) c) (N : CompactFormMeasures I n θ₀ c) :
    weightedStableOrbitalIntegral D C S he f.toFun =
      ((N.torus Set.univ).toReal : ℂ) * M.stableOrbitalIntegral
        (fun y => orbitalTest D γ₀ f.toFun ((D.harrisNormOneGroupChart C).symm y : G₁)) := by
  let b : ℝ≥0 := ⟨c / S.densityScale, (div_pos hc S.densityScale_pos).le⟩
  have hb : b ≠ 0 := by
    intro h
    exact (div_pos hc S.densityScale_pos).ne' (congrArg NNReal.toReal h)
  let S' := S.scaleDensity D C b hb
  have hc' : S'.densityScale = c := by
    change c / S.densityScale * S.densityScale = c
    exact div_mul_cancel₀ _ S.densityScale_pos.ne'
  clear_value b S'
  have hmeasure : weightedStableOrbitalIntegral D C S he f.toFun =
      weightedStableOrbitalIntegral D C S' he f.toFun := weightedStableOrbitalIntegral_eq D C S S' he _
  subst c
  have hint := stableOrbitalIntegral_unitary_eq D C μ hreg (multiplier_pos_of_isElliptic D C he)
    S' _ (inverse_chart_torusPoint_eq D C hdiag) M f.toFun
    (fun i => integrable_orbitalTest_of_isSemisimple D C f _ (S'.semisimple i) (S'.orbital i))
  rw [orbitalTest_eq_scale_smul D f γ, hs, ← orbitalTest_eq_scale_smul D f γ₀] at hint
  unfold weightedStableOrbitalIntegral at hmeasure ⊢
  rw [hmeasure, ← hint]
  congr 1
  exact_mod_cast compactFormMeasure_volume_eq_torus D C hc hθ
    (fun τ => congrArg Matrix.charpoly (hdiag τ)) (S'.compactForm he) N

private theorem singular_weightedIntegral_eq {χ : Subgroup.center G →* ℂˣ}
    (μ : Measure G₁) [IsHaarMeasure μ] {γ₀ : G} (f : TestFunction σ χ)
    (he : IsElliptic D C γ₀) (S : StableClassMeasures D C μ γ₀) {θ₀ : Angles}
    (hdiag : ∀ τ, P (normalized σ γ₀).val τ = Matrix.diagonal fun k => circlePoint (θ₀ (τ, k)))
    (Mz : TorusStableClassMeasures I n p (unitaryAmbientMeasure D C μ) θ₀ S.densityScale)
    (N : CompactFormMeasures I n θ₀ S.densityScale) :
    ((N.torus Set.univ).toReal : ℂ) * ((N.volume : ℂ) * Mz.signedStableOrbitalIntegral
        (fun y => orbitalTest D γ₀ f.toFun ((D.harrisNormOneGroupChart C).symm y : G₁))) =
      compactFormSign D C γ₀ * weightedStableOrbitalIntegral D C S he f.toFun := by
  have hpos := multiplier_pos_of_isElliptic D C he
  have hy₀ := inverse_chart_torusPoint_eq D C hdiag
  have hvol := compactFormMeasure_volume_eq_centralizer D C S.densityScale_pos
    (fun τ => congrArg Matrix.charpoly (hdiag τ)) (S.compactForm he) N
  let K : ℝ := (N.torus Set.univ).toReal
  have hK : 0 < K := compactFormMeasures_torus_volume_pos N
  have hKvol : K * N.volume = ((S.compactForm he).measure Set.univ).toReal := by
    rw [hvol]
    change K * ((N.centralizer Set.univ).toReal / K) = _
    field_simp
  let test (y : productUnitaryGroup I n p) := orbitalTest D γ₀ f.toFun
    ((D.harrisNormOneGroupChart C).symm y : G₁)
  have hsigned : Mz.signedStableOrbitalIntegral test =
      compactFormSign D C γ₀ * stableOrbitalIntegral D C S f.toFun := by
    apply weightedOrbitalIntegral_unitary_eq D C μ hpos S _ hy₀ Mz.toStableClassMeasures f.toFun
      (fun i => integrable_orbitalTest_of_isSemisimple D C f _ (S.semisimple i) (S.orbital i))
      (fun j => (-1 : ℂ) ^ noncompactCollisionCount I n p (Mz.angles j))
      (compactFormSign D C γ₀)
    intro j i hconj
    rw [centralizerSign_eq_of_isConj_torusPoint D C (S.inStableClass i) (S.semisimple i)
      (Mz.angles j) hconj, ← mul_assoc, compactFormSign_mul_self, one_mul]
  change (K : ℂ) * ((N.volume : ℂ) * Mz.signedStableOrbitalIntegral test) = _
  rw [← mul_assoc, ← Complex.ofReal_mul, hKvol, hsigned]
  simp only [weightedStableOrbitalIntegral]
  ring

end WeightedComparison

private theorem exists_angularTorusChart {γ₀ : G} (e₀ : IsElliptic D C γ₀)
    (d : I → Fin n → ℂ) (hd : ∀ τ k, Complex.normSq (d τ k) = (multiplier σ γ₀ : ℝ))
    (hdiag₀ : ∀ τ, P γ₀ τ = Matrix.diagonal (d τ)) :
    let a := harrisAngularDiagonalPoint D C (multiplier σ γ₀) d hd
    ∃ θ₀ : Angles,
      (∀ τ, P (normalized σ γ₀).val τ = Matrix.diagonal fun k => circlePoint (θ₀ (τ, k))) ∧
      (∀ x τ, P (normalized σ (a x)).val τ =
        Matrix.diagonal fun k => circlePoint ((θ₀ + x) (τ, k))) ∧
      ∀ x, IsRegularSemisimple D C (a x) ↔ vandermonde I n (θ₀ + x) ≠ 0 := by
  let a (x : Angles) := harrisAngularDiagonalPoint D C (multiplier σ γ₀) d hd x
  let ρ : ℝ := scale σ γ₀
  let z (τ : I) (k : Fin n) : ℂ := ((ρ⁻¹ : ℝ) : ℂ) * d τ k
  let θ₀ : Angles := fun r => (z r.1 r.2).arg
  have hpos := multiplier_pos_of_isElliptic D C e₀
  have hρ : ρ ^ 2 = (multiplier σ γ₀ : ℝ) := by
    change (Real.sqrt |(multiplier σ γ₀ : ℝ)|) ^ 2 = _
    rw [abs_of_pos hpos, Real.sq_sqrt hpos.le]
  have hρne : ρ ≠ 0 := (scale σ γ₀).ne_zero
  have hz (τ : I) (k : Fin n) : Complex.normSq (z τ k) = 1 := by
    dsimp only [z]
    rw [map_mul, Complex.normSq_ofReal, hd, ← hρ, ← pow_two, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero _ hρne)]
  have hθ₀ (τ : I) (k : Fin n) : circlePoint (θ₀ (τ, k)) = z τ k :=
    circlePoint_arg (hz τ k)
  have hγ₀ (τ : I) : P (normalized σ γ₀).val τ =
      Matrix.diagonal fun k => circlePoint (θ₀ (τ, k)) := by
    rw [pointMatrices_normalized, hdiag₀, ← Matrix.diagonal_smul]
    congr 1
    funext k
    exact (hθ₀ τ k).symm
  have hamult (x : Angles) : multiplier σ (a x) = multiplier σ γ₀ := rfl
  have hascale (x : Angles) : scale σ (a x) = scale σ γ₀ := scale_eq_of_multiplier_eq D (hamult x)
  have ha (x : Angles) (τ : I) : P (a x) τ = Matrix.diagonal (angularEntries d x τ) :=
    diagonalPoint_matrix D C _ _ _ _
  have hentry (x : Angles) (τ : I) (k : Fin n) : circlePoint ((θ₀ + x) (τ, k)) =
      ((ρ⁻¹ : ℝ) : ℂ) * angularEntries d x τ k := by
    rw [Pi.add_apply, circlePoint_add, hθ₀, angularEntries, circlePoint]
    exact mul_assoc _ _ _
  have hax (x : Angles) (τ : I) : P (normalized σ (a x)).val τ =
      Matrix.diagonal fun k => circlePoint ((θ₀ + x) (τ, k)) := by
    rw [pointMatrices_normalized, hascale, ha, ← Matrix.diagonal_smul]
    congr 1
    funext k
    exact (hentry x τ k).symm
  have hregular (x : Angles) : IsRegularSemisimple D C (a x) ↔
      vandermonde I n (θ₀ + x) ≠ 0 := by
    simp only [IsRegularSemisimple, ha, charpoly_roots_diagonal, Multiset.coe_nodup,
      List.nodup_ofFn, unitaryVandermonde_ne_zero_iff]
    constructor
    · intro h τ k l hkl
      apply h τ
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (inv_ne_zero hρne))
        (by simpa only [hentry] using hkl)
    · intro h τ k l hkl
      exact h τ (by simp only [hentry, hkl])
  exact ⟨θ₀, hγ₀, hax, hregular⟩

set_option maxHeartbeats 1500000 in
/-- The unitary smooth extension and singular limit give the smooth Harris numerator
and its prescribed derivative at the collision point. -/
theorem harrisShelstadWeylNumerator_of_unitary
    (hsmooth : UnitaryStableSmoothExtensionStatement I n p)
    (hlimit : UnitaryStableOrbitalLimitStatement I n p) : HarrisShelstadWeylNumeratorStatement D C := by
  let : Module.Finite ℚ A := D.finite_rat
  intro χ μ hμ f hvan γ₀ hss e₀ M₀ d hd hdiag₀
  have := hμ
  have := isHaarMeasure_unitaryAmbientMeasure D C μ
  let a (x : Angles) := harrisAngularDiagonalPoint D C (multiplier σ γ₀) d hd x
  obtain ⟨θ₀, hγ₀, hax, hregular⟩ := exists_angularTorusChart D C e₀ d hd hdiag₀
  have hamult (x : Angles) : multiplier σ (a x) = multiplier σ γ₀ := rfl
  have hascale (x : Angles) : scale σ (a x) = scale σ γ₀ := scale_eq_of_multiplier_eq D (hamult x)
  have hpos := multiplier_pos_of_isElliptic D C e₀
  let c := M₀.densityScale
  let test (y : productUnitaryGroup I n p) := orbitalTest D γ₀ f.toFun
    ((D.harrisNormOneGroupChart C).symm y : G₁)
  have hc : 0 < c := M₀.densityScale_pos
  have htest := isTestFunction_harrisUnitaryChart D C f γ₀
  have hvan' := hasNonEllipticStableVanishing_unitary D C μ f hvan γ₀ hc
  obtain ⟨Fext, hFext, hFeval⟩ := hsmooth (unitaryAmbientMeasure D C μ) c hc test htest hvan'
  have hy₀ := inverse_chart_torusPoint_eq D C hγ₀
  obtain ⟨Mz⟩ := nonempty_unitaryTorusStableClassMeasures D C μ hss e₀ θ₀ hy₀ hc
  obtain ⟨N₀⟩ := nonempty_compactFormMeasures θ₀ hc
  let K : ℝ := (N₀.torus Set.univ).toReal
  have hF₀ : Fext θ₀ = (N₀.volume : ℂ) * Mz.signedStableOrbitalIntegral test := by
    apply value_of_regular_limit θ₀ hFext.continuous
    intro ε hε
    obtain ⟨δ, hδ, hlim⟩ := hlimit (unitaryAmbientMeasure D C μ) c hc test htest hvan'
      θ₀ Mz N₀ ε hε
    refine ⟨δ, hδ, fun θ hdist hreg => ?_⟩
    let x := θ - θ₀
    have hx : θ₀ + x = θ := by dsimp [x]; abel
    have hreg' := (hregular x).mpr (by rwa [hx])
    have hya := inverse_chart_torusPoint_eq D C (hax x)
    rw [hx] at hya
    obtain ⟨M⟩ := nonempty_unitaryStableClassMeasures D C μ hreg'.isSemisimple
      (by rw [hamult]; exact hpos) _ hya hc
    rw [hFeval θ hreg M, dist_eq_norm]
    exact hlim θ hdist hreg M
  let B (x : Angles) := (K : ℂ) * Fext (θ₀ + x)
  have hB : ContDiff ℝ ∞ B := contDiff_const.mul (hFext.comp (by fun_prop))
  have hB₀ : B 0 = compactFormSign D C γ₀ * weightedStableOrbitalIntegral D C M₀ e₀ f.toFun := by
    change (K : ℂ) * Fext (θ₀ + 0) = _
    rw [add_zero, hF₀]
    exact singular_weightedIntegral_eq D C μ f e₀ M₀ hγ₀ Mz N₀
  refine ⟨fun x => harrisCollisionProduct d x * B x,
    (contDiff_harrisCollisionProduct d).mul hB, ?_, ?_, ?_⟩
  · intro r hr x hx
    have hzero : harrisCollisionProduct d x = 0 := by
      unfold harrisCollisionProduct
      apply Finset.prod_eq_zero hr
      exact imaginaryFactor_eq_zero.mpr hx
    simp only [hzero, zero_mul]
  · refine Eventually.of_forall fun x hreg S => ?_
    have hθ := (hregular x).mp hreg
    have he := isElliptic_harrisAngularDiagonalPoint D C (multiplier σ γ₀) d hd x
    have hpos' := multiplier_pos_of_isElliptic D C he
    obtain ⟨M⟩ := nonempty_unitaryStableClassMeasures D C μ hreg.isSemisimple hpos' _
      (inverse_chart_torusPoint_eq D C (hax x)) hc
    have hW := regular_weightedIntegral_eq D C μ f (hascale x) hreg he hθ (hax x) S hc M N₀
    change harrisCollisionProduct d x * ((K : ℂ) * Fext (θ₀ + x)) = _
    rw [hFeval _ hθ M, hW]
  · dsimp only
    rw [collisionProduct_jet d _ hB, hB₀]

/-- The unitary stable orbital limit at the Harris signature implies the Harris elliptic
limit with its compact-form weights and Kottwitz sign. -/
def HarrisShelstadUnitaryLimitReductionStatement : Prop :=
  UnitaryStableOrbitalLimitStatement I n p → HarrisShelstadEllipticLimitStatement D C

set_option maxHeartbeats 1500000 in
theorem harrisShelstadEllipticLimit_of_unitaryLimit :
    HarrisShelstadUnitaryLimitReductionStatement D C := by
  intro hlimit
  apply harrisShelstadEllipticLimit_of_diagonal D C
  let : Module.Finite ℚ A := D.finite_rat
  intro χ μ hμ f hvan γ₀ hss e₀ M₀ γ hreg hell packages hmult hγ hdiag₀ hdiag
  have := hμ
  have := isHaarMeasure_unitaryAmbientMeasure D C μ
  choose d₀ hd₀ using hdiag₀
  choose d hd using hdiag
  have hn₀ := normSq_diagonalEntries D C hd₀ e₀
  have hn (k : ℕ) (τ : I) (i : Fin n) : Complex.normSq (d k τ i) = (multiplier σ γ₀ : ℝ) := by
    rw [normSq_diagonalEntries D C (hd k) (hell k) τ i, hmult k]
  obtain ⟨x, hx, hγx⟩ := tendsto_angularParameters D C (multiplier σ γ₀) hγ d₀ hn₀ d hn hd₀ hd
  obtain ⟨θ₀, hθ₀, hax, hregular⟩ := exists_angularTorusChart D C e₀ d₀ hn₀ hd₀
  let θ (k : ℕ) : Angles := θ₀ + x k
  have hθ : Tendsto θ atTop (𝓝 θ₀) := by
    simpa only [θ, add_zero] using tendsto_const_nhds.add hx (a := θ₀)
  have hV (k : ℕ) : vandermonde I n (θ k) ≠ 0 :=
    (hregular (x k)).mp (by rw [hγx k]; exact hreg k)
  have hθk (k : ℕ) (τ : I) : P (normalized σ (γ k)).val τ =
      Matrix.diagonal fun j => circlePoint (θ k (τ, j)) := by
    rw [← hγx k]
    exact hax (x k) τ
  let c := M₀.densityScale
  have hc : 0 < c := M₀.densityScale_pos
  obtain ⟨Mz⟩ := nonempty_unitaryTorusStableClassMeasures D C μ hss e₀ θ₀
    (inverse_chart_torusPoint_eq D C hθ₀) hc
  obtain ⟨N₀⟩ := nonempty_compactFormMeasures θ₀ hc
  let S (k : ℕ) := Classical.choice (nonempty_unitaryStableClassMeasures D C μ
    (hreg k).isSemisimple (multiplier_pos_of_isElliptic D C (hell k))
    (torusPoint I n p (θ k)) (inverse_chart_torusPoint_eq D C (hθk k)) hc)
  let test (y : productUnitaryGroup I n p) := orbitalTest D γ₀ f.toFun
    ((D.harrisNormOneGroupChart C).symm y : G₁)
  have hlim : Tendsto (fun k => (S k).stableOrbitalIntegral test) atTop
      (𝓝 ((N₀.volume : ℂ) * Mz.signedStableOrbitalIntegral test)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hbound⟩ := hlimit (unitaryAmbientMeasure D C μ) c hc test
      (isTestFunction_harrisUnitaryChart D C f γ₀)
      (hasNonEllipticStableVanishing_unitary D C μ f hvan γ₀ hc) θ₀ Mz N₀ ε hε
    filter_upwards [Metric.tendsto_nhds.mp hθ δ hδ] with k hk
    rw [dist_eq_norm]
    exact hbound (θ k) hk (hV k) (S k)
  have hW (k : ℕ) := regular_weightedIntegral_eq D C μ f (scale_eq_of_multiplier_eq D (hmult k))
    (hreg k) (hell k) (hV k) (hθk k) (packages k) hc (S k) N₀
  have hvalue := singular_weightedIntegral_eq D C μ f e₀ M₀ hθ₀ Mz N₀
  have htorus : Tendsto (fun _ : ℕ => ((N₀.torus Set.univ).toReal : ℂ)) atTop
      (𝓝 ((N₀.torus Set.univ).toReal : ℂ)) := tendsto_const_nhds
  rw [mul_assoc]
  change Tendsto (fun k => weightedStableOrbitalIntegral D C (packages k) (hell k) f.toFun) atTop
    (𝓝 (compactFormSign D C γ₀ * weightedStableOrbitalIntegral D C M₀ e₀ f.toFun))
  simp_rw [hW, ← hvalue]
  exact htorus.mul hlim

end Langlands.Shimura.KottwitzReal

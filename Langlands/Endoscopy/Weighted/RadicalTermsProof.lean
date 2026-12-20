import Langlands.Endoscopy.Weighted.RadicalTerms
import Langlands.Endoscopy.Weighted.RadicalChangeProof
import Langlands.Endoscopy.Weighted.RadicalNormalizationReduction
import Langlands.Endoscopy.Weighted.LogChartsProof
import Langlands.Endoscopy.Weighted.LocalDeformationReduction
import Langlands.Endoscopy.Weighted.UnitRealizationReduction
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Group

/-! # Radical integrals in logarithmic coordinates -/

noncomputable section
open Classical Filter Topology CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.GroupScheme Langlands.Endoscopy.Weighted.LogGerm Langlands.LocalField
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie
open scoped Langlands.Endoscopy.Weighted.RationalLie

namespace Langlands.Endoscopy.Weighted.Unramified

universe t m

attribute [local instance] radicalTop radicalMeasurable

private theorem det_diagonal_action {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {n : ℕ} (e : Module.Basis (Fin n) F V) (T : Module.End F V) (r : Fin n → F)
    (h : ∀ i, T (e i) = r i • e i) : LinearMap.det T = ∏ i, r i := by
  have he : LinearMap.toMatrix e e T = Matrix.diagonal r := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [LinearMap.toMatrix_apply, h]
    · simp [LinearMap.toMatrix_apply, h, hij]
  rw [← LinearMap.det_toMatrix e, he, Matrix.det_diagonal]

/-- Each listed character avoids one in general position. The determinant
of the direct action is a unit near the identity. -/
theorem radicalRoots : RadicalRootsStatement.{t} := by
  intro F _ _ _ _ I _ S R
  let d : Torus F I → F := fun b => ∏ i, (eval (R.root i) b : F)
  have hc : Continuous d := by
    refine continuous_finsetProd _ fun i _ => Units.continuous_val.comp ?_
    exact continuous_finsetProd _ fun j _ => (continuous_apply j).zpow _
  have ho : IsOpen {z : F | residueNormalizedAbsoluteValue F z = 1} := by
    obtain ⟨m, ht, hd, hu⟩ := residueNormalizedMetric F
    have hs := @IsUltrametricDist.isOpen_sphere F m.toPseudoMetricSpace hu 0 1 one_ne_zero
    rw [ht] at hs
    simpa only [Metric.sphere, hd, sub_zero] using hs
  have hu : ∀ᶠ b in 𝓝 (1 : Torus F I), residueNormalizedAbsoluteValue F (d b) = 1 :=
    (ho.preimage hc).mem_nhds (by simp [d, LogGerm.eval])
  filter_upwards [hu] with b hb
  constructor
  · have hd : LinearMap.det (R.T b).toLinearMap = d b :=
      det_diagonal_action R.basis _ _ (R.action b)
    rw [LinearEquiv.det_coe_symm, hd, map_inv₀, hb, inv_one, Real.sqrt_one]
  · intro hpos
    rw [det_diagonal_action R.basis _ (fun i => 1 - (eval (R.root i) b : F)) (by
      intro i
      simp [sub_smul, R.action])]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr fun hi => ?_
    have he : eval (R.root i) b = 1 := Units.ext hi.symm
    rcases R.allowed i with h | h
    · exact hpos _ h he
    · apply hpos _ h
      rw [show eval (-(R.root i)) b = (eval (R.root i) b)⁻¹ by
        simp [LogGerm.eval, zpow_neg, Finset.prod_inv_distrib], he, inv_one]

section Compact

variable {I : Type} {F : Type t} [NontriviallyNormedField F] [MeasurableSpace F]
  [BorelSpace F] [ProperSpace F] [IsUltrametricDist F] {D : ℕ}

private theorem compact_integrability (L : LogChart F D) (j : L.J → I ⊕ I)
    {Y : Type m} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] (dy : Measure Y) [IsFiniteMeasure dy]
    (u : Torus F I → Y → (L.ι → F) → ℂ) (hnv : L.Nonvanishing (splitParameters 1 ∘ j))
    (hloc : ∀ y, ∀ z ∈ L.K, ∀ᶠ w in 𝓝 ((1 : Torus F I), y, z), u w.1 w.2.1 w.2.2 = u 1 y z) :
    ∀ᶠ b in 𝓝 (1 : Torus F I),
      let g := fun y => logIntegrand L.absolute (fun z => L.φ z * u b y z)
        (L.norms (splitParameters b ∘ j))
      (∀ y, IntegrableOn (g y) L.K L.μ) ∧ Integrable (fun y => ∫ z in L.K, g y z ∂L.μ) dy := by
  have hu : ∀ᶠ b in 𝓝 (1 : Torus F I), ∀ p ∈ (Set.univ : Set Y) ×ˢ L.K,
      u b p.1 p.2 = u 1 p.1 p.2 := by
    apply (isCompact_univ.prod L.compact).eventually_forall_of_forall_eventually
    rintro ⟨y, z⟩ ⟨-, hz⟩
    have ht : Tendsto (fun w : Torus F I × (Y × (L.ι → F)) => ((1 : Torus F I), w.2))
        (𝓝 (1, y, z)) (𝓝 (1, y, z)) :=
      (continuous_const.prodMk continuous_snd).tendsto' _ _ rfl
    filter_upwards [hloc y z hz, ht.eventually (hloc y z hz)] with w hw hw'
    exact hw.trans hw'.symm
  have hpar : Continuous (fun b : Torus F I => splitParameters b ∘ j) := by
    refine continuous_pi fun k => ?_
    simp only [Function.comp_apply, splitParameters]
    cases j k with
    | inl i => exact Units.continuous_val.comp (continuous_apply i)
    | inr i =>
      simp only [Sum.elim_inr, ← Units.val_inv_eq_inv_val]
      exact Units.continuous_coe_inv.comp (continuous_apply i)
  obtain ⟨_, _, hest⟩ := logCharts.{0,0,t}.2.1 F D
  obtain ⟨_, _, hnear⟩ := hest L _ hnv
  have hm : MeasurableSet L.K := L.compact.isClosed.measurableSet
  filter_upwards [hu, (hpar.tendsto 1).eventually hnear] with b hb hb'
  intro g
  have hu' (y : Y) (z : L.ι → F) (hz : z ∈ L.K) : u b y z = u 1 y z := hb (y, z) ⟨trivial, hz⟩
  constructor
  · intro y
    have hc : ContinuousOn (u b y) L.K := by
      refine ContinuousOn.congr (f := u 1 y) ?_ (hu' y)
      intro z hz
      have ht : Tendsto (fun z' : L.ι → F => ((1 : Torus F I), y, z')) (𝓝 z) (𝓝 (1, y, z)) :=
        (continuous_const.prodMk (continuous_const.prodMk continuous_id)).tendsto' _ _ rfl
      exact (continuousAt_const.congr ((ht.eventually (hloc y z hz)).mono
        fun z' h => h.symm)).continuousWithinAt
    obtain ⟨C, hC⟩ := L.compact.exists_bound_of_continuousOn hc
    have hg := hb'.1.mul_bdd (hc.aestronglyMeasurable hm)
      ((ae_restrict_mem hm).mono fun z hz => hC z hz)
    exact hg.congr (Eventually.of_forall fun z => by simp only [g, logIntegrand, mul_right_comm])
  · have hc : IsLocallyConstant (fun y => ∫ z in L.K, g y z ∂L.μ) := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro y
      have h : ∀ᶠ y' in 𝓝 y, ∀ z ∈ L.K, u 1 y' z = u 1 y z := by
        apply L.compact.eventually_forall_of_forall_eventually
        intro z hz
        have h₁ : Tendsto (fun w : Y × (L.ι → F) => ((1 : Torus F I), w)) (𝓝 (y, z))
            (𝓝 (1, y, z)) := (continuous_const.prodMk continuous_id).tendsto' _ _ rfl
        have h₂ : Tendsto (fun w : Y × (L.ι → F) => ((1 : Torus F I), y, w.2)) (𝓝 (y, z))
            (𝓝 (1, y, z)) :=
          (continuous_const.prodMk (continuous_const.prodMk continuous_snd)).tendsto' _ _ rfl
        filter_upwards [h₁.eventually (hloc y z hz), h₂.eventually (hloc y z hz)] with w hw hw'
        exact hw.trans hw'.symm
      filter_upwards [h] with y' hy'
      refine setIntegral_congr_fun hm fun z hz => ?_
      simp only [g, logIntegrand, hu' _ z hz, hy' z hz]
    exact hc.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

end Compact

open RadicalNormalization

/-- Integrate the substitution first in each fibre, then over the two
parameters. Only the *new* variables need a joint measure-preserving chart. -/
private theorem substitute_integrals {X : Type*} {N : Type*} {Y : Type*} {Z : Type*}
    [MeasurableSpace X] [MeasurableSpace N] [MeasurableSpace Y] [MeasurableSpace Z] {dx : Measure X} [SigmaFinite dx]
    {du : Measure N} [SigmaFinite du] {dy : Measure Y} {ν : Measure Z} {θ : X × N → Z}
    (hθ : MeasurePreserving θ (dx.prod du) ν) {K : Set Z} (hm : MeasurableSet K)
    (f : Y → X → N → ℂ) (g : Y → Z → ℂ) (c : X → N → N) {k : ℝ} (hk : 0 < k)
    (hmap : ∀ᵐ x ∂dx, AEMeasurable (c x) du ∧ du.map (c x) = ENNReal.ofReal k⁻¹ • du)
    (hfg : ∀ y, ∀ᵐ x ∂dx, ∀ᵐ n ∂du, f y x n = K.indicator (g y) (θ (x, c x n)))
    (hg : ∀ y, IntegrableOn (g y) K ν) (hy : Integrable (fun y => ∫ z in K, g y z ∂ν) dy) :
    ((∀ᵐ y ∂dy, ∀ᵐ x ∂dx, Integrable (f y x) du) ∧
      (∀ᵐ y ∂dy, Integrable (fun x => ∫ n, f y x n ∂du) dx) ∧
      Integrable (fun y => ∫ x, ∫ n, f y x n ∂du ∂dx) dy) ∧
    (∫ y, ∫ x, ∫ n, f y x n ∂du ∂dx ∂dy) = k⁻¹ • (∫ y, ∫ z in K, g y z ∂ν ∂dy) := by
  have hinner (y : Y) : (∀ᵐ x ∂dx, Integrable (f y x) du) ∧
      Integrable (fun x => ∫ n, f y x n ∂du) dx ∧
      (∫ x, ∫ n, f y x n ∂du ∂dx) = k⁻¹ • (∫ z in K, g y z ∂ν) := by
    have hi := (hg y).integrable_indicator hm
    let G := (K.indicator (g y)) ∘ θ
    have hG : Integrable G (dx.prod du) := (hθ.integrable_comp hi.aestronglyMeasurable).mpr hi
    have hsub : ∀ᵐ x ∂dx, Integrable (f y x) du ∧ (∫ n, f y x n ∂du) =
        k⁻¹ • ∫ n, G (x, n) ∂du := by
      filter_upwards [hmap, hfg y, hG.prod_right_ae] with x hc he hgx
      exact integral_of_map_eq_smul hc.1 hk hc.2 he hgx
    refine ⟨hsub.mono fun x hx => hx.1,
      (hG.integral_prod_left.smul k⁻¹).congr (hsub.mono fun x hx => hx.2.symm), ?_⟩
    rw [integral_congr_ae (hsub.mono fun x hx => hx.2), integral_smul, ← integral_prod G hG]
    have hmeas : AEStronglyMeasurable (K.indicator (g y)) ((dx.prod du).map θ) := by
      rw [hθ.map_eq]
      exact hi.aestronglyMeasurable
    unfold G
    rw [Function.comp_def, ← integral_map hθ.measurable.aemeasurable hmeas, hθ.map_eq,
      integral_indicator hm]
  have he := Eventually.of_forall (f := ae dy) fun y => (hinner y).2.2
  exact ⟨⟨Eventually.of_forall fun y => (hinner y).1, Eventually.of_forall fun y => (hinner y).2.1,
    (hy.smul k⁻¹).congr (he.mono fun y h => h.symm)⟩, (integral_congr_ae he).trans (integral_smul _ _)⟩

variable {I : Type} [Fintype I] {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {S : Finset (I → ℤ)} {D : ℕ}

namespace RadicalOrbit

private theorem map_of_compatible (R : RadicalOrbit F S) (ξ : RationalPoint.levi R.χ)
    (du : Measure (RationalPoint.unipotent R.χ)) [du.IsHaarMeasure] (b : Torus F I)
    (hT : LinearMap.det (1 - (R.T b).toLinearMap) ≠ 0) (hξ : R.Compatible ξ) :
    du.map (radicalChange R.χ (R.a b * ξ)) = ENNReal.ofReal ((residueNormalizedAbsoluteValue F
      (LinearMap.det (1 - (R.T b).toLinearMap)))⁻¹) • du := by
  have : FiniteDimensional F (radicalSpace R.χ) := Module.Finite.of_basis R.basis
  obtain ⟨hc, U, hU, hu⟩ := hξ
  have hcomm : Commute U (R.T b).toLinearMap := by
    refine LinearMap.ext fun v => Subtype.ext ?_
    change (U (R.T b v) : RationalLie.Space R.G) = (R.T b (U v) : RationalLie.Space R.G)
    rw [hu, R.inverse, R.inverse, hu, smul_smul, smul_smul, ← mul_inv_rev, ← mul_inv_rev]
    have he : (R.a b : rationalPoints R.G) * ξ = ξ * R.a b := congrArg Subtype.val (hc b).eq
    rw [he]
  have hdet := det_one_sub_mul _ _ hcomm hU hT
  rw [← hdet]
  refine (radicalChangeStatement F R.G R.χ (R.a b * ξ) _ ?_ (hdet.trans_ne hT) du).2
  intro v
  simp only [LinearMap.sub_apply, Module.End.one_apply, Module.End.mul_apply, Submodule.coe_sub,
    LinearEquiv.coe_coe, hu, R.inverse, smul_smul, Subgroup.coe_mul, mul_inv_rev]

omit [CharZero F] in
private theorem change_mul (R : RadicalOrbit F S) (z : RationalPoint.levi R.χ)
    (n : RationalPoint.unipotent R.χ) :
    (n : rationalPoints R.G)⁻¹ * z * n = (z : rationalPoints R.G) * radicalChange R.χ z n := by
  change (n : rationalPoints R.G)⁻¹ * z * n = (z : rationalPoints R.G) *
    ((((z : rationalPoints R.G)⁻¹) * n * ((z : rationalPoints R.G)⁻¹)⁻¹)⁻¹ * n)
  group

private local instance : NontriviallyNormedField F := LocalGalois.localNormedField F
private local instance : MeasurableSpace F := borel F

/-- Successive integrability in the original variables and the formula for the
normalized term. The weight identity is used only on the chart support. -/
theorem term_integrable_eq (R : RadicalOrbit F S)
    {X : Type t} [MeasurableSpace X] (dx : Measure X) [SigmaFinite dx]
    (ξ : X → RationalPoint.levi R.χ) (du : Measure (RationalPoint.unipotent R.χ))
    [du.IsHaarMeasure] [SigmaFinite du]
    {Y : Type m} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] (dy : Measure Y) [IsFiniteMeasure dy]
    (test : Torus F I → Y → X → rationalPoints R.G → ℂ)
    (weight : Torus F I → X → RationalPoint.unipotent R.χ → ℂ)
    (L : LogChart F D) (j : L.J → I ⊕ I)
    (θ : X × RationalPoint.unipotent R.χ → L.ι → F)
    (u : Torus F I → Y → (L.ι → F) → ℂ)
    (hξ : ∀ᵐ x ∂dx, R.Compatible (ξ x)) (hθ : MeasurePreserving θ (dx.prod du) L.μ)
    (hnv : L.Nonvanishing (splitParameters 1 ∘ j))
    (hloc : ∀ y, ∀ z ∈ L.K, ∀ᶠ w in 𝓝 ((1 : Torus F I), y, z), u w.1 w.2.1 w.2.2 = u 1 y z)
    (htest : ∀ᶠ b in 𝓝[positions F S] 1, ∀ y, ∀ᵐ x ∂dx, ∀ᵐ n : RationalPoint.unipotent R.χ ∂du,
      test b y x ((R.a b * ξ x : RationalPoint.levi R.χ) * (n : rationalPoints R.G)) =
        L.K.indicator (fun z => L.φ z * u b y z) (θ (x, n)))
    (hw : ∀ᶠ b in 𝓝[positions F S] 1, ∀ᵐ x ∂dx, ∀ᵐ n ∂du,
      let z := θ (x, radicalChange R.χ (R.a b * ξ x) n)
      z ∈ L.K → weight b x n =
        (logWeight L.absolute (fun ω => L.norms (splitParameters b ∘ j) ω z) : ℂ)) :
    ∀ᶠ b in 𝓝[positions F S] 1,
      let f := fun y x (n : RationalPoint.unipotent R.χ) => test b y x
        ((n : rationalPoints R.G)⁻¹ * (R.a b * ξ x : RationalPoint.levi R.χ) * (n : rationalPoints R.G)) *
        weight b x n
      ((∀ᵐ y ∂dy, ∀ᵐ x ∂dx, Integrable (f y x) du) ∧
        (∀ᵐ y ∂dy, Integrable (fun x => ∫ n, f y x n ∂du) dx) ∧
        Integrable (fun y => ∫ x, ∫ n, f y x n ∂du ∂dx) dy) ∧
      R.term dx ξ du dy test weight b = ∫ y, ∫ z in L.K,
        logIntegrand L.absolute (fun z => L.φ z * u b y z) (L.norms (splitParameters b ∘ j)) z ∂L.μ ∂dy := by
  have : BorelSpace F := ⟨rfl⟩
  have := LocalGalois.localNormedField_ultrametric F
  have : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  have : FiniteDimensional F (RationalLie.Space R.G) := GroupScheme.Lie.finite_lieKernel_of_smooth R.G
  filter_upwards [htest, hw, self_mem_nhdsWithin,
    (radicalRoots F I S R).filter_mono nhdsWithin_le_nhds,
    (compact_integrability L j dy u hnv hloc).filter_mono nhdsWithin_le_nhds]
    with b ht hw' hb hroot hi
  intro f
  let k := residueNormalizedAbsoluteValue F (LinearMap.det (1 - (R.T b).toLinearMap))
  have hT := hroot.2 hb
  have hk : 0 < k := AbsoluteValue.pos _ hT
  let c := fun x => radicalChange R.χ (R.a b * ξ x)
  let g := fun y => logIntegrand L.absolute (fun z => L.φ z * u b y z) (L.norms (splitParameters b ∘ j))
  have hmap : ∀ᵐ x ∂dx, AEMeasurable (c x) du ∧ du.map (c x) = ENNReal.ofReal k⁻¹ • du :=
    hξ.mono fun x hx => ⟨(measurable_radicalChange R.χ _).aemeasurable,
      R.map_of_compatible _ du b hT hx⟩
  have hfg : ∀ y, ∀ᵐ x ∂dx, ∀ᵐ n ∂du, f y x n = L.K.indicator (g y) (θ (x, c x n)) := by
    intro y
    filter_upwards [ht y, hw', hmap] with x htx hwx hcx
    have hp := (Measure.tendsto_ae_map hcx.1).eventually
      (hcx.2.symm ▸ Measure.ae_smul_measure htx (ENNReal.ofReal k⁻¹))
    filter_upwards [hp, hwx] with n hn hwn
    unfold f
    rw [R.change_mul, hn]
    by_cases hz : θ (x, c x n) ∈ L.K
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, hwn hz]
      rfl
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, zero_mul]
  obtain ⟨hint, he⟩ := substitute_integrals hθ L.compact.isClosed.measurableSet f g c hk hmap hfg hi.1 hi.2
  refine ⟨hint, ?_⟩
  have hD := twistedDiscriminantFactor_opposite (R.T b) hT R.e
    (RationalLie.conjugation R.G (R.a b)).toLinearEquiv (R.split b)
  simpa only [term, factor, f, g, hroot.1, Complex.ofReal_one, one_mul] using cancel_factor hk.ne' hD he

end RadicalOrbit

/-- Generic equality with a single compact term, at the same degree. -/
theorem radicalCompact : RadicalCompactStatement.{t,m} := by
  intro F _ _ _ _ _ I _ S D
  let := LocalGalois.localNormedField F
  let : MeasurableSpace F := borel F
  intro f hf
  obtain ⟨R, X, _, dx, _, ξ, du, _, _, Y, tY, cY, mY, oY, dy, fY, test, weight, L, j, θ, u,
    hξ, hθ, hnv, hloc, ht, hw, rfl⟩ := hf
  refine ⟨_, ⟨L, j, Y, tY, cY, mY, oY, dy, fY, u, hnv, hloc, rfl⟩, ?_⟩
  have h := R.term_integrable_eq dx ξ du dy test weight L j θ u hξ hθ hnv hloc ht hw
  exact eventually_nhdsWithin_iff.mp (h.mono fun b hb => hb.2)

/-- Pass from individual terms to a generic representative of a finite linear
combination. No agreement at the identity itself is required. -/
theorem radicalLimit : RadicalLimitStatement.{t,m} := by
  intro F _ _ _ _ _ I _ S hsep D f hf
  let := LocalGalois.localNormedField F
  let : MeasurableSpace F := borel F
  have hne : (𝓝[positions F S] (1 : Torus F I)).NeBot := by
    refine ⟨fun hbot => one_ne_zero (hsep 1 0 (Submodule.zero_mem _) ?_)⟩
    have h0 : ∀ᶠ _ in 𝓝[positions F S] (1 : Torus F I), (1 : ℂ) = 0 := by
      rw [hbot]
      exact Filter.eventually_bot
    exact eventually_nhdsWithin_iff.mp h0
  obtain ⟨h, hh, hfh⟩ := hf
  have hspan : ∃ g ∈ Submodule.span ℂ (compactTerms.{t,m} F I D),
      h =ᶠ[𝓝[positions F S] 1] g := by
    clear hfh
    induction hh using Submodule.span_induction with
    | mem h hh =>
      obtain ⟨g, hg, he⟩ := radicalCompact.{t,m} F I S D h hh
      exact ⟨g, Submodule.subset_span hg, eventually_nhdsWithin_iff.mpr he⟩
    | zero => exact ⟨0, zero_mem _, EventuallyEq.rfl⟩
    | add a b _ _ ha hb =>
      obtain ⟨u, hu, hau⟩ := ha
      obtain ⟨v, hv, hbv⟩ := hb
      exact ⟨u + v, add_mem hu hv, hau.add hbv⟩
    | smul c a _ ha =>
      obtain ⟨u, hu, hau⟩ := ha
      exact ⟨c • u, Submodule.smul_mem _ c hu, hau.const_smul c⟩
  obtain ⟨g, hg, hhg⟩ := hspan
  have he : f =ᶠ[𝓝[positions F S] 1] h := eventually_nhdsWithin_iff.mpr hfh
  have hv : CompactValue.{t,m} S f (g 1) :=
    ⟨D, g, hg, eventually_nhdsWithin_iff.mp (he.trans hhg), rfl⟩
  have ht := (compactValue_of compactTermsReduction splitRadius logCharts.{0,0,t}.2.1 F I S f _ hv).1
  exact ht.limUnder_eq.symm ▸ And.intro hv ht

/-- The determinant, compact substitution and generic limit for radical terms. -/
theorem radicalTermsStatement : RadicalTermsStatement.{t,m} :=
  ⟨radicalRoots, radicalCompact, radicalLimit⟩

end Langlands.Endoscopy.Weighted.Unramified

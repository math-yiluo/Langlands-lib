import Langlands.Analysis.ResolventWaveAdjoint
import Langlands.Representation.RealReductive.CartanWaveOnL2
import Mathlib.Analysis.LocallyConvex.HahnBanach

/-!
# The evaluation kernel of a Cartan wave average

Evaluation at the identity after a smooth time average is a bounded
functional of the input in Haar `L²`. Its Riesz vector has a smooth
representative, obtained by applying the adjoint of a time average
with a differentiated profile.
-/

noncomputable section

open Filter Function Langlands.Analysis Langlands.Analysis.SumOfSquares Langlands.LinearLieGroup
  MeasureTheory Set
open scoped BoundedContinuousFunction ContDiff ENNReal InnerProductSpace Manifold Topology

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup.CasimirForm

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G} (B : R.CasimirForm)

private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [μ.IsHaarMeasure] [μ.Regular] [μ.IsMulRightInvariant] [μ.IsInvInvariant]

local notation "D₀" => R.smoothTestFunctions
local notation "H" => Lp ℂ 2 μ
local notation "j" => R.smoothTestToL2 μ
local notation "P" => B.shiftedCartanTestAction
local notation "X" => B.sumOfSquaresTestDerivative μ
local notation "A₀" => B.cartanTestWaveAverage μ
local notation "A₁" => B.cartanTestWaveAverageOnTests μ

omit [μ.IsMulRightInvariant] [μ.IsInvInvariant] in
theorem adjoint_cartanTestWaveAverage (b : ℝ) {a : ℝ → ℂ}
    (ha : Continuous a) (hc : HasCompactSupport a) :
    (A₀ b a ha hc).adjoint = A₀ b (ResolventWave.conjProfile a)
      (ResolventWave.continuous_conjProfile ha) (ResolventWave.hasCompactSupport_conjProfile hc) :=
  ResolventWave.adjoint_average (resolvent_isPositive X)
    (denseRange_resolvent X (R.denseRange_smoothTestToL2 μ)) b ha hc

private def waveEval (b : ℝ) (a : ℝ → ℂ) (ha : ContDiff ℝ ∞ a)
    (hc : HasCompactSupport a) : H →L[ℂ] ℂ :=
  (BoundedContinuousFunction.evalCLM (𝕜 := ℂ) (1 : G)).comp
    (B.cartanWaveEnvelopingBCF μ b a ha hc 1)

/-- The Riesz vector of evaluation at the identity after the Cartan wave average. -/
def cartanWaveKernelL2 (b : ℝ) (a : ℝ → ℂ) (ha : ContDiff ℝ ∞ a)
    (hc : HasCompactSupport a) : H :=
  (InnerProductSpace.toDual ℂ H).symm (B.waveEval μ b a ha hc)

theorem inner_cartanWaveKernelL2 (b : ℝ) {a : ℝ → ℂ} (ha : ContDiff ℝ ∞ a)
    (hc : HasCompactSupport a) (v : H) :
    ⟪B.cartanWaveKernelL2 μ b a ha hc, v⟫_ℂ = B.cartanWaveEnvelopingBCF μ b a ha hc 1 v 1 :=
  InnerProductSpace.toDual_symm_apply

theorem inner_cartanWaveKernelL2_smoothTestToL2 (b : ℝ) {a : ℝ → ℂ} (ha : ContDiff ℝ ∞ a)
    (hc : HasCompactSupport a) (f : D₀) :
    ⟪B.cartanWaveKernelL2 μ b a ha hc, j f⟫_ℂ = (A₁ b a ha.continuous hc f : G → ℂ) 1 := by
  rw [B.inner_cartanWaveKernelL2 μ b ha hc,
    B.cartanWaveEnvelopingBCF_smoothTestToL2 μ b ha hc, map_one, Module.End.one_apply]

omit [μ.IsInvInvariant] in
private theorem exists_waveGraphEval :
    ∃ ℓ : H →L[ℂ] ℂ, ∀ f : D₀,
      ℓ (j ((P ^ (Module.finrank ℝ R.lieAlgebra + 1)) f)) = (f : G → ℂ) 1 := by
  let e := (j).comp (P ^ (Module.finrank ℝ R.lieAlgebra + 1))
  let ev : D₀ →ₗ[ℂ] ℂ :=
    { toFun := fun f => (f : G → ℂ) 1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  obtain ⟨C, _, hC⟩ := B.exists_norm_eval_le_shiftedCartanTestAction_pow μ
  have hbound : ∃ C : ℝ, ∀ f : D₀, ‖ev f‖ ≤ C * ‖e f‖ :=
    ⟨C, fun f => hC f 1⟩
  obtain ⟨ℓ, hℓ⟩ := StrongDual.exists_extension e.range (ev.compLeftInverse e)
  exact ⟨ℓ, fun f => (hℓ ⟨e f, LinearMap.mem_range_self e f⟩).trans
    (LinearMap.compLeftInverse_apply_of_bdd _ _ hbound f (e f) rfl)⟩

theorem exists_contMDiff_ae_eq_cartanWaveKernelL2 (b : ℝ) {a : ℝ → ℂ} (ha : ContDiff ℝ ∞ a)
    (hc : HasCompactSupport a) :
    ∃ k : G → ℂ, ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ k ∧
      (B.cartanWaveKernelL2 μ b a ha hc : G → ℂ) =ᵐ[μ] k := by
  obtain ⟨ℓ, hℓ⟩ := B.exists_waveGraphEval μ
  obtain ⟨q, hq, hqc, _, hpow⟩ :=
    B.exists_shiftedCartanTestAction_pow_cartanTestWaveAverageOnTests μ b ha hc
      (Module.finrank ℝ R.lieAlgebra + 1)
  let v := (InnerProductSpace.toDual ℂ H).symm ℓ
  have hΦ : B.cartanWaveKernelL2 μ b a ha hc = (A₀ b q hq.continuous hqc).adjoint v := by
    apply ext_inner_right ℂ
    intro x
    refine congr_fun ((innerSL ℂ (B.cartanWaveKernelL2 μ b a ha hc)).continuous.ext_on
      (R.denseRange_smoothTestToL2 μ)
      (innerSL ℂ ((A₀ b q hq.continuous hqc).adjoint v)).continuous ?_) x
    rintro _ ⟨f, rfl⟩
    change ⟪B.cartanWaveKernelL2 μ b a ha hc, j f⟫_ℂ =
      ⟪(A₀ b q hq.continuous hqc).adjoint v, j f⟫_ℂ
    rw [B.inner_cartanWaveKernelL2_smoothTestToL2 μ b ha hc,
      ContinuousLinearMap.adjoint_inner_left]
    change _ = ⟪(InnerProductSpace.toDual ℂ H).symm ℓ, A₀ b q hq.continuous hqc (j f)⟫_ℂ
    rw [InnerProductSpace.toDual_symm_apply, ← B.smoothTestToL2_cartanTestWaveAverageOnTests μ,
      ← hpow, hℓ]
  rw [hΦ, B.adjoint_cartanTestWaveAverage μ b hq.continuous hqc]
  let hq' := ResolventWave.contDiff_conjProfile hq
  let hqc' := ResolventWave.hasCompactSupport_conjProfile hqc
  exact ⟨B.cartanWaveEnvelopingBCF μ b (ResolventWave.conjProfile q) hq' hqc' 1 v,
    B.contMDiff_cartanWaveEnvelopingBCF μ b hq' hqc' 1 v,
    B.cartanTestWaveAverage_ae_eq_cartanWaveEnvelopingBCF μ b hq' hqc' v⟩

omit [MeasurableSpace G] [BorelSpace G] in
private theorem one_mem_interior_cartanTube {ε : ℝ} (hε : 0 < ε) :
    (1 : G) ∈ interior (R.cartanTube B ε) := by
  have h0 : (1 : G) ∈ R.cartanTube B 0 := by
    change ∃ k ∈ R.maximalCompact, ∃ Y ∈ R.pSpace, B.form Y Y ≤ 0 ^ 2 ∧ (1 : G) = k * R.exp Y
    exact ⟨1, R.maximalCompact.one_mem, 0, R.pSpace.zero_mem, by simp, by simp [R.exp_zero]⟩
  have hrad := (B.mem_cartanTube_iff_cartanRadius_le (1 : G) le_rfl).mp h0
  refine mem_interior_iff_mem_nhds.mpr (mem_of_superset
    ((isOpen_lt B.continuous_cartanRadius continuous_const).mem_nhds (hrad.trans_lt hε)) ?_)
  exact fun g hg => (B.mem_cartanTube_iff_cartanRadius_le g hε.le).mpr hg.le

private theorem waveEval_eq_zero_of_mem_orthogonal_cartanTubeL2
    (b : ℝ) {a : ℝ → ℂ} (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    {r ε : ℝ} (hr : 0 ≤ r) (hε : 0 < ε) (hs : ∀ s, a s ≠ 0 → |s| ≤ r)
    (v : H) (hv : v ∈ (B.cartanTubeL2 μ (ε + r))ᗮ) :
    B.cartanWaveEnvelopingBCF μ b a ha hc 1 v 1 = 0 := by
  let := R.t2Space
  let := R.secondCountableTopology
  let := ChartedSpace.locallyCompactSpace R.lieAlgebra G
  let T := R.cartanTube B ε
  let F : G → ℂ := B.cartanWaveEnvelopingBCF μ b a ha hc 1 v
  have hF := B.contMDiff_cartanWaveEnvelopingBCF μ b ha hc 1 v
  have hT : IsCompact T := B.isCompact_cartanTube ε
  have h1 : ({1} : Set G) ⊆ interior T := singleton_subset_iff.mpr (B.one_mem_interior_cartanTube hε)
  obtain ⟨χ, hχ, hχ₀, hχpos⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    𝓘(ℝ, R.lieAlgebra) (n := ⊤) isClosed_singleton h1
  have hχ₁ : χ 1 = 1 := hχ.self_of_nhdsSet _ (mem_singleton _)
  let f : G → ℂ := fun g => (χ g : ℂ) * F g
  have hf : ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ f := by
    have hm : ContDiff ℝ ∞ (fun z : ℂ × ℂ => z.1 * z.2) :=
      contDiff_fst.mul contDiff_snd
    exact hm.contMDiff.comp ((contMDiff_prod_module_iff
      (fun g => ((χ g : ℂ), F g))).mpr ⟨Complex.ofRealCLM.contMDiff.comp χ.contMDiff, hF⟩)
  have hfs : tsupport f ⊆ T := closure_minimal
    (fun g hg => by_contra fun hnot => hg (by simp [f, hχ₀ g hnot])) hT.isClosed
  let q : D₀ := ⟨f, hf, hT.of_isClosed_subset (isClosed_tsupport f) hfs⟩
  let a' := ResolventWave.conjProfile a
  let ha' := ResolventWave.continuous_conjProfile ha.continuous
  let hc' := ResolventWave.hasCompactSupport_conjProfile hc
  have hs' (s : ℝ) (hne : a' s ≠ 0) : |s| ≤ r :=
    hs s (fun h => hne (by simp [a', ResolventWave.conjProfile, h]))
  have hx : A₀ b a' ha' hc' (j q) ∈ B.cartanTubeL2 μ (ε + r) :=
    B.average_smoothTestToL2_mem_cartanTubeL2 μ hε.le hr q hfs b ha' hc' hs'
  have hinner : ⟪j q, A₀ b a ha.continuous hc v⟫_ℂ = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_left, B.adjoint_cartanTestWaveAverage μ b ha.continuous hc]
    exact (Submodule.mem_orthogonal _ _).mp hv _ hx
  have hpair : ⟪j q, A₀ b a ha.continuous hc v⟫_ℂ =
      ((∫ g, χ g * Complex.normSq (F g) ∂μ : ℝ) : ℂ) := by
    rw [MeasureTheory.L2.inner_def, ← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [R.smoothTestToL2_ae_eq μ q,
      B.cartanTestWaveAverage_ae_eq_cartanWaveEnvelopingBCF μ b ha hc v] with g hq hF'
    rw [hq, hF', RCLike.inner_apply]
    change F g * star ((χ g : ℂ) * F g) = ((χ g * Complex.normSq (F g) : ℝ) : ℂ)
    rw [star_mul, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul,
      Complex.normSq_eq_conj_mul_self]
    ring
  by_contra hne
  have hc : Continuous (fun g => χ g * Complex.normSq (F g)) :=
    χ.contMDiff.continuous.mul (Complex.continuous_normSq.comp hF.continuous)
  have hcs : HasCompactSupport (fun g => χ g * Complex.normSq (F g)) :=
    HasCompactSupport.intro hT fun g hg => by simp [hχ₀ g hg]
  have hpos : 0 < ∫ g, χ g * Complex.normSq (F g) ∂μ :=
    integral_pos_of_integrable_nonneg_nonzero hc (hc.integrable_of_hasCompactSupport hcs)
      (fun g => mul_nonneg (hχpos g).1 (Complex.normSq_nonneg _))
      (show χ 1 * Complex.normSq (F 1) ≠ 0 by
        rw [hχ₁, one_mul]
        exact (Complex.normSq_pos.mpr hne).ne')
  exact hpos.ne' (Complex.ofReal_eq_zero.mp (hpair.symm.trans hinner))

theorem cartanWaveKernelL2_mem_cartanTubeL2_add (b : ℝ) {a : ℝ → ℂ}
    (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    {r ε : ℝ} (hr : 0 ≤ r) (hε : 0 < ε) (hs : ∀ s, a s ≠ 0 → |s| ≤ r) :
    B.cartanWaveKernelL2 μ b a ha hc ∈ B.cartanTubeL2 μ (ε + r) := by
  let M := B.cartanTubeL2 μ (ε + r)
  have hM : M.topologicalClosure = M :=
    SetLike.coe_injective (B.isClosed_cartanTubeL2 μ (ε + r)).closure_eq
  change B.cartanWaveKernelL2 μ b a ha hc ∈ M
  rw [← hM, ← M.orthogonal_orthogonal_eq_closure]
  refine (Submodule.mem_orthogonal' _ _).mpr fun v hv => ?_
  rw [B.inner_cartanWaveKernelL2 μ b ha hc]
  exact B.waveEval_eq_zero_of_mem_orthogonal_cartanTubeL2 μ b ha hc hr hε hs v hv

theorem tsupport_subset_cartanTube_of_ae_eq_cartanWaveKernelL2 (b : ℝ) {a : ℝ → ℂ}
    (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) {r : ℝ} (hr : 0 ≤ r)
    (hs : ∀ s, a s ≠ 0 → |s| ≤ r) {k : G → ℂ} (hk : Continuous k)
    (hkeq : (B.cartanWaveKernelL2 μ b a ha hc : G → ℂ) =ᵐ[μ] k) :
    tsupport k ⊆ R.cartanTube B r := by
  let := R.t2Space
  refine closure_minimal (fun g hg => ?_) (B.isCompact_cartanTube r).isClosed
  by_contra hnot
  have hpos : r < B.cartanRadius g :=
    lt_of_not_ge (fun h => hnot ((B.mem_cartanTube_iff_cartanRadius_le g hr).mpr h))
  let ε := (B.cartanRadius g - r) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  let T := R.cartanTube B (ε + r)
  have hT : IsOpen Tᶜ := (B.isCompact_cartanTube _).isClosed.isOpen_compl
  have haez := (B.mem_cartanTubeL2_iff μ (add_nonneg hε.le hr)).mp
    (B.cartanWaveKernelL2_mem_cartanTubeL2_add μ b ha hc hr hε hs)
  have hae : k =ᵐ[μ.restrict Tᶜ] 0 := by
    apply (ae_restrict_iff' hT.measurableSet).mpr
    filter_upwards [haez, hkeq] with x hx hxeq hxT
    exact hxeq.symm.trans (hx hxT)
  have hz := Measure.eqOn_open_of_ae_eq hae hT hk.continuousOn continuousOn_const
  apply hg
  apply hz
  intro hgt
  have he := (B.mem_cartanTube_iff_cartanRadius_le g (add_nonneg hε.le hr)).mp hgt
  dsimp [ε] at he
  linarith

private theorem exists_smoothTest_ae_eq_conj_cartanWaveKernelL2 (b : ℝ) {a : ℝ → ℂ}
    (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) :
    ∃ k : D₀, (B.cartanWaveKernelL2 μ b a ha hc : G → ℂ) =ᵐ[μ] fun g => star ((k : G → ℂ) g) := by
  let := R.t2Space
  obtain ⟨k, hk, hkeq⟩ := B.exists_contMDiff_ae_eq_cartanWaveKernelL2 μ b ha hc
  obtain ⟨t, ht⟩ := hc.isCompact.isBounded.exists_norm_le
  let r := max t 0
  have hr : 0 ≤ r := le_max_right _ _
  have hs (s : ℝ) (h : a s ≠ 0) : |s| ≤ r :=
    ((Real.norm_eq_abs s) ▸ ht s (subset_tsupport _ h)).trans (le_max_left _ _)
  have hts := B.tsupport_subset_cartanTube_of_ae_eq_cartanWaveKernelL2 μ b ha hc hr hs hk.continuous hkeq
  have hkc : HasCompactSupport k :=
    (B.isCompact_cartanTube r).of_isClosed_subset (isClosed_tsupport k) hts
  let k' : G → ℂ := fun g => star (k g)
  have hk' : ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ k' :=
    Complex.conjCLE.contDiff.contMDiff.comp hk
  have hk'c : HasCompactSupport k' := hkc.mono'
    (fun g hg => subset_tsupport _ (by simpa [k', mem_support] using hg))
  refine ⟨⟨k', hk', hk'c⟩, ?_⟩
  simpa only [k', star_star] using hkeq

/-- The smooth compactly supported kernel representing evaluation after
the Cartan wave average under the bilinear integration pairing. -/
def cartanWaveKernel (b : ℝ) (a : ℝ → ℂ) (ha : ContDiff ℝ ∞ a)
    (hc : HasCompactSupport a) : D₀ :=
  (B.exists_smoothTest_ae_eq_conj_cartanWaveKernelL2 μ b ha hc).choose

theorem cartanWaveKernelL2_ae_eq_conj_cartanWaveKernel (b : ℝ) {a : ℝ → ℂ}
    (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) :
    (B.cartanWaveKernelL2 μ b a ha hc : G → ℂ) =ᵐ[μ]
      fun g => star ((B.cartanWaveKernel μ b a ha hc : G → ℂ) g) :=
  (B.exists_smoothTest_ae_eq_conj_cartanWaveKernelL2 μ b ha hc).choose_spec

theorem tsupport_cartanWaveKernel_subset (b : ℝ) {a : ℝ → ℂ} (ha : ContDiff ℝ ∞ a)
    (hc : HasCompactSupport a) {r : ℝ} (hr : 0 ≤ r) (hs : ∀ s, a s ≠ 0 → |s| ≤ r) :
    tsupport (B.cartanWaveKernel μ b a ha hc : G → ℂ) ⊆ R.cartanTube B r := by
  let k := B.cartanWaveKernel μ b a ha hc
  have hsupport : support (fun g => star ((k : G → ℂ) g)) = support (k : G → ℂ) := by
    ext g
    simp [mem_support]
  have h := B.tsupport_subset_cartanTube_of_ae_eq_cartanWaveKernelL2 μ b ha hc hr hs
    k.2.1.continuous.star (B.cartanWaveKernelL2_ae_eq_conj_cartanWaveKernel μ b ha hc)
  rwa [tsupport, hsupport] at h

theorem integral_cartanWaveKernel_mul_smoothTest (b : ℝ) {a : ℝ → ℂ} (ha : ContDiff ℝ ∞ a)
    (hc : HasCompactSupport a) (f : D₀) :
    (∫ g, (B.cartanWaveKernel μ b a ha hc : G → ℂ) g * (f : G → ℂ) g ∂μ) =
      (A₁ b a ha.continuous hc f : G → ℂ) 1 := by
  rw [← B.inner_cartanWaveKernelL2_smoothTestToL2 μ b ha hc, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [B.cartanWaveKernelL2_ae_eq_conj_cartanWaveKernel μ b ha hc,
    R.smoothTestToL2_ae_eq μ f] with g hk hf
  rw [hk, hf, RCLike.inner_apply]
  change _ = (f : G → ℂ) g * star (star ((B.cartanWaveKernel μ b a ha hc : G → ℂ) g))
  rw [star_star, mul_comm]

theorem cartanTestWaveAverageOnTests_apply_eq_integral_cartanWaveKernel (b : ℝ) {a : ℝ → ℂ}
    (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) (f : D₀) (x : G) :
    (A₁ b a ha.continuous hc f : G → ℂ) x =
      ∫ g, (B.cartanWaveKernel μ b a ha hc : G → ℂ) g * (f : G → ℂ) (x * g) ∂μ := by
  let L := R.leftTranslateSmoothTest x⁻¹
  have hL : L (A₁ b a ha.continuous hc f) = A₁ b a ha.continuous hc (L f) := by
    apply R.smoothTestToL2_injective μ
    dsimp only [L]
    rw [R.smoothTestToL2_leftTranslateSmoothTest, B.smoothTestToL2_cartanTestWaveAverageOnTests μ,
      B.smoothTestToL2_cartanTestWaveAverageOnTests μ,
      R.smoothTestToL2_leftTranslateSmoothTest]
    exact DFunLike.congr_fun
      (B.cartanTestWaveAverage_commute_leftTranslate μ x⁻¹ b ha.continuous hc).eq.symm (j f)
  have he := B.integral_cartanWaveKernel_mul_smoothTest μ b ha hc (L f)
  rw [← hL] at he
  simpa only [L, R.leftTranslateSmoothTest_apply, inv_inv, mul_one] using he.symm

end Langlands.RealReductive.RealReductiveGroup.CasimirForm

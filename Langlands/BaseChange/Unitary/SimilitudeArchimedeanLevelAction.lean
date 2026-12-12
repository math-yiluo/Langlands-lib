import Langlands.BaseChange.Unitary.SimilitudeLevelKernelAction

/-! # Scalar descent of the level-fixed adelic action -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open AlgebraicGeometry CategoryTheory MeasureTheory
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme Langlands.Hecke Langlands.TraceFormula
open Langlands.HarmonicAnalysis (SchwartzBruhat)
open scoped CategoryTheory.MonObj CompactlySupported

namespace Langlands.BaseChange.Unitary

variable {k : Type} [Field k] [NumberField k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {S : Finset (Langlands.Global.FinitePlace k)} {U : SimilitudeTensorLevel k G S}

local notation "A" => AdelicGroupPoints k G
local notation "A∞" => InfiniteAdelicGroupPoints k G
local notation "Af" => FiniteAdelicGroupPoints k G

private local instance : MeasurableSpace A∞ := borel _
private local instance : MeasurableSpace Af := borel _
private local instance : BorelSpace A∞ := ⟨rfl⟩
private local instance : BorelSpace Af := ⟨rfl⟩

/-- The finite tensor factor is bi-invariant under the full finite level. -/
theorem SimilitudeTensorTest.exists_finiteFactor (f : SimilitudeTensorTest k G U) :
    ∃ b : SchwartzBruhat Af, (∀ x, f.global x = f.arch (infinite k G x) * b (finite k G x)) ∧
      (∀ y ∈ U.finiteOpenSubgroup, ∀ x, b (y * x) = b x ∧ b (x * y) = b x) := by
  let V := fun v => (U.level v).toSubgroup
  let K := finiteTensorTail k G S V
  have ho : IsOpen (K : Set Af) :=
    Subgroup.isOpen_mono (H₁ := U.finiteOpenSubgroup.toSubgroup) (H₂ := K)
      (fun x hx v _ => (U.mem_finiteOpenSubgroup x).mp hx v) U.finiteOpenSubgroup.isOpen
  have hc : IsClopen (K : Set Af) := ⟨Subgroup.isClosed_of_isOpen K ho, ho⟩
  let b := finiteSchwartzTensor k G S V hc U.compactProduct f.atFinite
  refine ⟨b, fun x => ?_, fun y hy x => ?_⟩
  · rw [f.tensor]
    congr 1
    exact (finiteSchwartzTensor_apply_finite k G S V hc U.compactProduct f.atFinite x).symm
  · obtain ⟨_, hb⟩ := adelicFiniteSchwartzTensor k G S V hc U.compactProduct U.level
      (fun v _ => U.compactLevel v)
    let J := finiteSchwartzTensorLevel k G S V hc U.level
    have hJ : y ∈ J := by
      have h := (U.mem_finiteOpenSubgroup y).mp hy
      exact ⟨fun v _ => h v, fun v _ => h v⟩
    have hb' : b ∈ TestFunction.biInvariant J.toSubgroup J.toSubgroup := hb f.atFinite
      (fun v _ => ⟨fun y x => by simpa only [OneMemClass.coe_one, mul_one] using f.biLevel v y 1 x,
        fun y x => by simpa only [OneMemClass.coe_one, one_mul] using f.biLevel v 1 y x⟩)
    exact ⟨hb'.1 ⟨y, hJ⟩ x, hb'.2 ⟨y, hJ⟩ x⟩

variable {i : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G} {I : Type} [Fintype I] {n : ℕ}

local notation "T" => Gm (Spec (CommRingCat.of k))
local notation "e" => splitTorus.gmIso (Spec (CommRingCat.of k))
local notation "μQ" => positiveRationalQuotientHaarMeasure k G T i
local notation "Γ" => positiveRationalSubgroup k G T i
local notation "Scalars" => SimilitudeArchScalars I
local notation "CompactFactors" => SimilitudeArchCompact I n

private theorem integral_tensor_weight
    (U : SimilitudeTensorLevel k G S) (f : C_c(A∞, ℂ)) (b : C_c(Af, ℂ)) (M : C(A, ℂ)) :
    (∫ x, similitudeAdelicTensor f b x * M x ∂(Measure.haar : Measure A)) =
      ∫ z, f z * (∫ x, b x * M (pair k G z x) ∂U.finiteMeasure) ∂U.infiniteMeasure := by
  let := U.finiteHaar
  let := U.infiniteHaar
  let : SigmaFinite U.finiteMeasure := by infer_instance
  let F : A∞ × Af → ℂ := fun z => f z.1 * (b z.2 * M (pair k G z.1 z.2))
  have hF : Integrable F (U.infiniteMeasure.prod U.finiteMeasure) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact (f.continuous.comp continuous_fst).mul
        ((b.continuous.comp continuous_snd).mul (M.continuous.comp (continuous_pair k G)))
    · refine HasCompactSupport.intro (f.hasCompactSupport.prod b.hasCompactSupport)
        fun z hz => ?_
      by_contra hn
      exact hz ⟨subset_tsupport f (left_ne_zero_of_mul hn),
        subset_tsupport b (left_ne_zero_of_mul (right_ne_zero_of_mul hn))⟩
  calc
    _ = ∫ z, F z ∂U.infiniteMeasure.prod U.finiteMeasure := by
      rw [← U.productMeasure]
      let E := (split k G).toHomeomorph.toMeasurableEquiv
      change _ = ∫ z, F z ∂Measure.map E Measure.haar
      rw [integral_map_equiv E F]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        change similitudeAdelicTensor f b x * M x = f (infinite k G x) *
          (b (finite k G x) * M (pair k G (infinite k G x) (finite k G x)))
        rw [pair_projections, similitudeAdelicTensor_apply, mul_assoc]
    _ = _ := by
      rw [integral_prod F hF]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun z => by simp only [F, integral_const_mul]

private def chartFiniteWeight
    (a : SimilitudeArchimedeanChart (k := k) (G := G) i I n)
    (U : SimilitudeTensorLevel k G S) (b : C_c(Af, ℂ)) (M : C(A, ℂ))
    (z : Scalars × CompactFactors) : ℂ :=
  ∫ x, b x * M (pair k G (a.coordinates.symm z) x) ∂U.finiteMeasure

private theorem continuous_chartFiniteWeight
    (a : SimilitudeArchimedeanChart (k := k) (G := G) i I n)
    (U : SimilitudeTensorLevel k G S) (b : C_c(Af, ℂ)) (M : C(A, ℂ)) :
    Continuous (chartFiniteWeight a U b M) := by
  let := U.finiteHaar
  let j : Scalars × CompactFactors → A∞ := a.coordinates.symm
  have hj : Continuous j := a.coordinates.symm.continuous
  let W (z : Scalars × CompactFactors) (x : Af) :=
    b x * M (pair k G (j z) x)
  let P (z : (Scalars × CompactFactors) × Af) : A∞ × Af := (j z.1, z.2)
  have hP : Continuous P := (hj.comp continuous_fst).prodMk continuous_snd
  have hM : Continuous (fun z => M (pair k G (P z).1 (P z).2)) :=
    (M.continuous.comp (continuous_pair k G)).comp hP
  have hW : Continuous (Function.uncurry W) :=
    (b.continuous.comp continuous_snd).mul hM
  have hr (z : Scalars × CompactFactors) :
      (∫ x in tsupport b, W z x ∂U.finiteMeasure) = chartFiniteWeight a U b M z :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      dsimp only [W]
      rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  have hr' : Continuous (fun z => ∫ x in tsupport b, W z x ∂U.finiteMeasure) :=
    continuous_parametric_integral_of_continuous hW b.hasCompactSupport
  exact (continuous_congr hr).mp hr'

private theorem chartFiniteWeight_shift
    (hG : IsConnectedReductive G) (d : SimilitudeTraceNormalization k G i)
    {U : SimilitudeTensorLevel k G S}
    (a : SimilitudeArchimedeanChart (k := k) (G := G) i I n) (ha : a.AtLevel U)
    (b : C_c(Af, ℂ)) (hbi : ∀ y ∈ U.finiteOpenSubgroup, ∀ x, b (y * x) = b x)
    (M : C(A, ℂ)) (hM : ∀ c ∈ Γ, c ∈ Subgroup.center A → ∀ x, M (c * x) = M x)
    (t : Scalars) (ht : a.torus t = 1) (s : Scalars) (z : CompactFactors) :
    chartFiniteWeight a U b M (t * s, z) = chartFiniteWeight a U b M (s, z) := by
  let := U.finiteHaar
  let W (z : Scalars × CompactFactors) (x : Af) :=
    b x * M (pair k G (a.coordinates.symm z) x)
  obtain ⟨y, hy, hΓ, hc⟩ := a.exists_central_kernelPair hG d ha t ht
  let c := pair k G (a.coordinates.symm (t, 1)) y
  change (∫ x, W (t * s, z) x ∂U.finiteMeasure) = ∫ x, W (s, z) x ∂U.finiteMeasure
  calc
    _ = ∫ x, W (t * s, z) (y * x) ∂U.finiteMeasure :=
      (integral_mul_left_eq_self (W (t * s, z)) y).symm
    _ = _ := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro x
      have hcoord : (t * s, z) = (t, 1) * (s, z) :=
        Prod.ext rfl (one_mul z).symm
      have hprod : pair k G (a.coordinates.symm (t * s, z)) (y * x) =
          c * pair k G (a.coordinates.symm (s, z)) x := by
        dsimp only [c]
        rw [pair_mul, hcoord, map_mul]
      change b (y * x) * M (pair k G (a.coordinates.symm (t * s, z)) (y * x)) =
        b x * M (pair k G (a.coordinates.symm (s, z)) x)
      rw [hbi y hy x, hprod, hM c hΓ hc]

private theorem exists_chartScalarWeight
    (hG : IsConnectedReductive G) (d : SimilitudeTraceNormalization k G i)
    {U : SimilitudeTensorLevel k G S}
    (a : SimilitudeArchimedeanChart (k := k) (G := G) i I n) (ha : a.AtLevel U)
    (b : C_c(Af, ℂ)) (hbi : ∀ y ∈ U.finiteOpenSubgroup, ∀ x, b (y * x) = b x)
    (p : SimilitudeArchimedeanSector I n) (M : C(A, ℂ))
    (hM : ∀ c ∈ Γ, c ∈ Subgroup.center A → ∀ x, M (c * x) = M x) :
    ∃ q : C(SimilitudeArchScalarTorus I, ℂ), ∀ s,
      q (a.torus s) = ∫ z, p.compactProjector z * chartFiniteWeight a U b M (s, z)
        ∂a.measureCompact := by
  let := a.measureCompactHaar
  let q₀ (s : Scalars) := ∫ z, p.compactProjector z * chartFiniteWeight a U b M (s, z)
    ∂a.measureCompact
  have hq₀ : Continuous q₀ := by
    simpa only [Measure.restrict_univ] using
      (continuous_parametric_integral_of_continuous («μ» := a.measureCompact)
        ((p.continuous_compactProjector.comp continuous_snd).mul
          (continuous_chartFiniteWeight a U b M)) isCompact_univ)
  have hfact : Function.FactorsThrough q₀ a.torus := by
    intro s t hst
    have hker : a.torus (s * t⁻¹) = 1 := by
      rw [map_mul, map_inv, hst, mul_inv_cancel]
    change (∫ z, p.compactProjector z * chartFiniteWeight a U b M (s, z)
      ∂a.measureCompact) =
      ∫ z, p.compactProjector z * chartFiniteWeight a U b M (t, z) ∂a.measureCompact
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun z => congrArg (p.compactProjector z * ·) (by
      simpa only [inv_mul_cancel_right] using
        chartFiniteWeight_shift hG d a ha b hbi M hM (s * t⁻¹) hker t z)
  have hquot : IsOpenQuotientMap a.torus :=
    ⟨a.torusSurjective, a.torus.continuous,
      a.torus.toMonoidHom.isOpenMap_of_sigmaCompact a.torusSurjective a.torus.continuous⟩
  let w₀ : C(Scalars, ℂ) := ⟨q₀, hq₀⟩
  let τ : C(Scalars, SimilitudeArchScalarTorus I) := ⟨a.torus, a.torus.continuous⟩
  have hτ : Topology.IsQuotientMap τ := hquot.isQuotientMap
  have hwτ : Function.FactorsThrough w₀ τ := hfact
  exact ⟨hτ.lift w₀ hwτ, fun s => DFunLike.congr_fun (hτ.lift_comp w₀ hwτ) s⟩

/-- A matrix coefficient of the integrated action of a level-fixed adelic
tensor is an integral of its scalar density against a weight on the scalar torus. -/
theorem exists_similitudeTensorMatrixWeight
    (hG : IsConnectedReductive G) (d : SimilitudeTraceNormalization k G i)
    {U : SimilitudeTensorLevel k G S}
    (a : SimilitudeArchimedeanChart (k := k) (G := G) i I n) (ha : a.AtLevel U)
    (b : C_c(Af, ℂ)) (hbi : ∀ y ∈ U.finiteOpenSubgroup, ∀ x, b (y * x) = b x)
    (p : SimilitudeArchimedeanSector I n) (u v : Lp ℂ 2 μQ) :
    ∃ q : C(SimilitudeArchScalarTorus I, ℂ), ∀ h : C_c(Scalars, ℂ),
      inner ℂ u (similitudeIntegratedAction k G i d
        (similitudeAdelicTensor (similitudeChartTensor a h p) b) v) =
        ∫ s, h s * q (a.torus s) ∂a.measureScalar := by
  let := d.finiteIndex
  let := d.rightInvariant
  let π := haarQuotientL2BoundedRightAction k G T i d.injective PUnit e d.central
  let L : Lp ℂ 2 μQ →L[ℂ] ℂ := innerSL ℂ u
  let M : C(A, ℂ) := ⟨fun z => L (π z v), L.continuous.comp
    (haarQuotientL2OrbitMap k G T i d.injective PUnit e d.central v).continuous⟩
  have hM (c : A) (hΓ : c ∈ Γ) (hc : c ∈ Subgroup.center A) (x : A) :
      M (c * x) = M x := by
    have hπ (u : Lp ℂ 2 μQ) : π c u = u :=
      similitudeQuotientRightAction_eq_self_of_central d c hΓ hc u
    change L (π (c * x) v) = L (π x v)
    simp only [map_mul, mul_apply_eq_comp, hπ]
  obtain ⟨q, hq⟩ := exists_chartScalarWeight hG d a ha b hbi p M hM
  let w := chartFiniteWeight a U b M
  have hw : Continuous w := continuous_chartFiniteWeight a U b M
  refine ⟨q, fun h => ?_⟩
  let fArch := similitudeChartTensor a h p
  let f := similitudeAdelicTensor fArch b
  let R := similitudeIntegratedAction k G i d f
  change L (R v) = _
  calc
    _ = ∫ x, f x * M x ∂(Measure.haar : Measure A) := by
      have hI := haarQuotientL2ActionIntegrand_integrable k G T i d.injective PUnit e d.central
        Measure.haar f (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport) v
      change Integrable (fun x => f x • π x v) (Measure.haar : Measure A) at hI
      rw [show R v = ∫ x, f x • π x v ∂(Measure.haar : Measure A) from rfl,
        ← L.integral_comp_comm hI]
      simp only [map_smul, smul_eq_mul, M, ContinuousMap.coe_mk]
    _ = ∫ z, fArch z * (∫ x, b x * M (pair k G z x) ∂U.finiteMeasure) ∂U.infiniteMeasure :=
      integral_tensor_weight U fArch b M
    _ = ∫ z, fArch z * w (a.coordinates z) ∂U.infiniteMeasure := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun z => by
        simp only [w, chartFiniteWeight, ContinuousMulEquiv.symm_apply_apply]
    _ = ∫ s, h s * (∫ z, p.compactProjector z * w (s, z) ∂a.measureCompact) ∂a.measureScalar :=
      integral_similitudeChartTensor_mul a ha h p w hw
    _ = _ := by simp only [hq, w]

/-- A level-fixed adelic tensor acts by zero if its scalar factor integrates
to zero against every continuous function on the chart's scalar torus. -/
theorem similitudeIntegratedAction_eq_zero_of_scalar
    (hG : IsConnectedReductive G) (d : SimilitudeTraceNormalization k G i)
    {U : SimilitudeTensorLevel k G S}
    (a : SimilitudeArchimedeanChart (k := k) (G := G) i I n) (ha : a.AtLevel U)
    (f : SimilitudeTensorTest k G U) (h : C_c(Scalars, ℂ)) (p : SimilitudeArchimedeanSector I n)
    (hf : f.arch = similitudeChartTensor a h p)
    (hzero : ∀ q : C(SimilitudeArchScalarTorus I, ℂ),
      ∫ x, h x * q (a.torus x) ∂a.measureScalar = 0) :
    similitudeIntegratedAction k G i d f.global = 0 := by
  obtain ⟨b, hb, hbi⟩ := f.exists_finiteFactor
  have hg : f.global = similitudeAdelicTensor (similitudeChartTensor a h p)
      (TestFunction.toCompactlySupported b) := by
    apply DFunLike.ext
    intro x
    rw [hb, hf, similitudeAdelicTensor_apply]
    rfl
  refine ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun u => ?_
  obtain ⟨q, hq⟩ := exists_similitudeTensorMatrixWeight hG d a ha (TestFunction.toCompactlySupported b)
    (fun y hy x => (hbi y hy x).1) p u v
  rw [hg, zero_apply, inner_zero_right, hq]
  exact hzero q

end Langlands.BaseChange.Unitary

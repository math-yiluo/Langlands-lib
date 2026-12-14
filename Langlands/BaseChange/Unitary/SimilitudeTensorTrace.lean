import Langlands.BaseChange.Unitary.SimilitudeArchimedeanLevelAction
import Langlands.BaseChange.Unitary.SimilitudeScalarTrace
import Langlands.BaseChange.Unitary.SimilitudeTensorConvolutions
import Langlands.Analysis.TraceClassIdealProof

/-! # Scalar Fourier coefficients of adelic tensor traces -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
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
variable {i : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G} {I : Type} [Fintype I] {n : ℕ}

local notation "T" => Gm (Spec (CommRingCat.of k))
local notation "e" => splitTorus.gmIso (Spec (CommRingCat.of k))
local notation "μQ" => positiveRationalQuotientHaarMeasure k G T i
local notation "Scalars" => SimilitudeArchScalars I
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
local notation "E" => Lp ℂ 2 μQ

namespace SimilitudeArchimedeanChart
variable (a : SimilitudeArchimedeanChart (k := k) (G := G) i I n)
  (d : SimilitudeTraceNormalization k G i)
  (p : SimilitudeArchimedeanSector I n)

local notation "R" => similitudeIntegratedAction k G i d
local notation "π" => haarQuotientL2BoundedRightAction k G T i d.injective PUnit e d.central

private def scalarInclusion : Scalars →ₜ* A where
  toFun s := ofInfinite k G (a.coordinates.symm (s, 1))
  map_one' := by change ofInfinite k G (a.coordinates.symm 1) = 1; rw [map_one, map_one]
  map_mul' x y := by
    rw [show (x * y, (1 : SimilitudeArchCompact I n)) = (x, 1) * (y, 1) from
      Prod.ext rfl (one_mul _).symm, map_mul, map_mul]
  continuous_toFun := (ofInfinite k G).continuous.comp (a.coordinates.symm.continuous.comp
    (continuous_id.prodMk continuous_const))

private theorem translate_action (finTest : C_c(Af, ℂ)) (x : Scalars) (h g : C_c(Scalars, ℂ))
    (hg : ∀ s, g (x * s) = h s) (v : E) :
    letI := d.finiteIndex
    letI := d.rightInvariant
    π (a.scalarInclusion x) (R (similitudeAdelicTensor (similitudeChartTensor a h p) finTest) v) =
      R (similitudeAdelicTensor (similitudeChartTensor a g p) finTest) v := by
  let := d.finiteIndex
  let := d.rightInvariant
  let f := similitudeAdelicTensor (similitudeChartTensor a h p) finTest
  let f' := similitudeAdelicTensor (similitudeChartTensor a g p) finTest
  let c := a.scalarInclusion x
  have hf (y : A) : f' (c * y) = f y := by
    change f' (ofInfinite k G (a.coordinates.symm (x, 1)) * y) = _
    simp only [f', f, similitudeAdelicTensor_apply, similitudeChartTensor_apply,
      map_mul, infinite_ofInfinite, finite_ofInfinite, one_mul, ContinuousMulEquiv.apply_symm_apply,
      Prod.fst_mul, Prod.snd_mul, hg]
  have hI := haarQuotientL2ActionIntegrand_integrable k G T i d.injective PUnit e d.central
    Measure.haar f (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport) v
  change Integrable (fun y => f y • π y v) (Measure.haar : Measure A) at hI
  change π c (∫ y, f y • π y v ∂(Measure.haar : Measure A)) =
    ∫ y, f' y • π y v ∂(Measure.haar : Measure A)
  rw [← (π c).integral_comp_comm hI, ← integral_mul_left_eq_self (fun y => f' y • π y v) c]
  simp only [hf, map_smul, map_mul, mul_apply_eq_comp]

/-- The integrated tensors with fixed finite and compact factors, followed on
 the input side by an arbitrary bounded operator, form a scalar trace family. -/
def scalarFamily (J : E →L[ℂ] E) (finTest : C_c(Af, ℂ)) (hG : IsConnectedReductive G) (ha : a.AtLevel U)
    (hbi : ∀ y ∈ U.finiteOpenSubgroup, ∀ z, finTest (y * z) = finTest z) :
    ScalarTraceFamily (H := E) (X := Scalars) (Y := SimilitudeArchScalarTorus I) a.measureScalar a.torus (fun h =>
      (R (similitudeAdelicTensor (similitudeChartTensor a h p) finTest)).comp J) := by
  letI := d.finiteIndex
  letI := d.rightInvariant
  refine ⟨(π).comp a.scalarInclusion.toMonoidHom,
    fun x => norm_haarQuotientL2BoundedRightAction k G T i d.injective PUnit e d.central
      (a.scalarInclusion x),
    fun v => (haarQuotientL2OrbitMap k G T i d.injective PUnit e d.central v).continuous.comp
      a.scalarInclusion.continuous, a.torusSurjective, fun u v => ?_⟩
  obtain ⟨q, hq⟩ := exists_similitudeTensorMatrixWeight hG d a ha finTest hbi p u (J v)
  refine ⟨q, fun h x => ?_⟩
  let g : C_c(Scalars, ℂ) := ⟨⟨fun s => h (x⁻¹ * s), h.continuous.comp
    (continuous_const.mul continuous_id)⟩, h.hasCompactSupport.comp_homeomorph
      (Homeomorph.mulLeft x⁻¹)⟩
  have hg (s : Scalars) : g (x * s) = h s := congrArg h (inv_mul_cancel_left x s)
  let := a.measureScalarHaar
  change inner ℂ u (π (a.scalarInclusion x)
    (R (similitudeAdelicTensor (similitudeChartTensor a h p) finTest) (J v))) = _
  rw [a.translate_action d p finTest x h g hg, hq,
    ← integral_mul_left_eq_self (fun s => g s * q (a.torus s)) x]
  simp only [hg, map_mul]

private theorem commonFiniteFactor (f : SimilitudeTensorTest k G U) :
    ∃ b : SchwartzBruhat Af, (∀ g : SimilitudeTensorTest k G U, g.atFinite = f.atFinite →
      ∀ x, g.global x = g.arch (infinite k G x) * b (finite k G x)) ∧
      (∀ y ∈ U.finiteOpenSubgroup, ∀ x, b (y * x) = b x ∧ b (x * y) = b x) := by
  let V := fun v => (U.level v).toSubgroup
  let K := finiteTensorTail k G S V
  have ho : IsOpen (K : Set Af) :=
    Subgroup.isOpen_mono (H₁ := U.finiteOpenSubgroup.toSubgroup) (H₂ := K)
      (fun x hx v _ => (U.mem_finiteOpenSubgroup x).mp hx v) U.finiteOpenSubgroup.isOpen
  have hc : IsClopen (K : Set Af) := ⟨Subgroup.isClosed_of_isOpen K ho, ho⟩
  let b := finiteSchwartzTensor k G S V hc U.compactProduct f.atFinite
  refine ⟨b, fun g he x => ?_, fun y hy x => ?_⟩
  · rw [g.tensor, he]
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

/-- The trace is the value at one of a continuous function whose character
coefficients are computed using any projected tests with the same finite factors. -/
theorem exists_traceCoefficients (J : E →L[ℂ] E) (hG : IsConnectedReductive G)
    (ha : a.AtLevel U) (f : SimilitudeTensorTest k G U) (h : C_c(Scalars, ℂ))
    (hf : f.arch = similitudeChartTensor a h p) :
    ∃ t : C(SimilitudeArchScalarTorus I, ℂ),
      t 1 = operatorTrace ((R f.global).comp J) ∧
      ∀ (χ : SimilitudeArchScalarTorus I →ₜ* Circle) (u : SimilitudeTensorTest k G U),
        u.atFinite = f.atFinite →
        IsSimilitudeArchimedeanProjection a { p with character := χ } u.arch →
        (∫ z, star (χ z : ℂ) * t z ∂a.measureTorus) =
          (∫ s, h s * (χ (a.torus s) : ℂ) ∂a.measureScalar) * operatorTrace ((R u.global).comp J) := by
  let := a.measureScalarHaar
  let := a.measureTorusHaar
  obtain ⟨b, hb, hbi⟩ := commonFiniteFactor f
  let b' := TestFunction.toCompactlySupported b
  let Tst (g : C_c(Scalars, ℂ)) := similitudeAdelicTensor (similitudeChartTensor a g p) b'
  have he (u : SimilitudeTensorTest k G U) (hu : u.atFinite = f.atFinite)
      (g : C_c(Scalars, ℂ)) (hg : u.arch = similitudeChartTensor a g p) : Tst g = u.global := by
    apply DFunLike.ext
    intro x
    rw [hb u hu x, hg]
    rfl
  have ht (u : SimilitudeTensorTest k G U) : IsTraceClass ((R u.global).comp J) :=
    isTraceClass_precomp _ _ (isTraceClass_similitudeIntegratedAction_of_finiteConvolutionSum
      k G i d _ (SimilitudeTensorTest.finiteConvolutionSum k G u))
  let fam := a.scalarFamily d p J b' hG ha (fun y hy x => (hbi y hy x).1)
  have ht' : IsTraceClass ((R (Tst h)).comp J) := by rw [he f rfl h hf]; exact ht f
  obtain ⟨t, htr⟩ := fam.exists_trace h ht'
  refine ⟨t, ?_, fun χ u hu hp => ?_⟩
  · have h1 := htr 1
    rw [map_one a.torus, map_one fam.π] at h1
    rw [← he f rfl h hf]
    exact h1
  · obtain ⟨g, hg, hχ⟩ := hp
    have hg' : u.arch = similitudeChartTensor a g p := by
      refine DFunLike.ext _ _ fun x => ?_
      have hcoord := hg (a.coordinates x)
      rw [ContinuousMulEquiv.symm_apply_apply] at hcoord
      exact hcoord
    have htu : IsTraceClass ((R (Tst g)).comp J) := by rw [he u hu g hg']; exact ht u
    rw [← he u hu g hg']
    exact fam.coefficient h a.measureTorus ht' t htr g htu χ hχ

end SimilitudeArchimedeanChart
end Langlands.BaseChange.Unitary

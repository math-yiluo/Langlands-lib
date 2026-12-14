import Langlands.BaseChange.Unitary.SimilitudeFiniteSpectralProjector
import Langlands.BaseChange.Unitary.SimilitudePlaceAction
import Langlands.TraceFormula.IsotypicTrace.OccurrenceHilbertSum

/-! # A fixed archimedean projection for variable finite levels -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option maxRecDepth 3000

open AlgebraicGeometry CategoryTheory MeasureTheory
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme Langlands.Hecke Langlands.TraceFormula
open Langlands.TraceFormula.MultiPlace
open scoped CategoryTheory.MonObj CompactlySupported

namespace Langlands.BaseChange.Unitary.SimilitudeTensorTest

variable {k : Type} [Field k] [NumberField k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {S : Finset (Langlands.Global.FinitePlace k)} {U : SimilitudeTensorLevel k G S}
  {i : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G} {I : Type} [Fintype I] {n : ℕ}
  (d : SimilitudeTraceNormalization k G i) (f : SimilitudeTensorTest k G U)

local notation "A" => AdelicGroupPoints k G
local notation "Af" => FiniteAdelicGroupPoints k G
local notation "Ai" => InfiniteAdelicGroupPoints k G
local notation "T" => Gm (Spec (CommRingCat.of k))
local notation "e" => splitTorus.gmIso (Spec (CommRingCat.of k))
local notation "E" => Lp ℂ 2 (positiveRationalQuotientHaarMeasure k G T i)
local notation "R" => similitudeIntegratedAction k G i d
local notation "π" => haarQuotientL2BoundedRightAction k G T i d.injective PUnit e d.central
local notation "hn" => norm_haarQuotientL2BoundedRightAction k G T i d.injective PUnit e d.central
local notation "hc" => haarQuotientL2OrbitMap k G T i d.injective PUnit e d.central

private local instance : MeasurableSpace Ai := borel _
private local instance : MeasurableSpace Af := borel _
private local instance : BorelSpace Ai := ⟨rfl⟩
private local instance : BorelSpace Af := ⟨rfl⟩

/-- Convolution with the infinite component alone. -/
def archOperator : E →L[ℂ] E :=
  letI := d.finiteIndex
  letI := d.rightInvariant
  letI := U.infiniteHaar
  compactlySupportedIntegratedAction U.infiniteMeasure ((π).comp (ofInfinite k G).toMonoidHom)
    (fun g => hn (ofInfinite k G g)) (fun x => (hc x).continuous.comp (ofInfinite k G).continuous)
    f.arch

/-- Finite adelic convolution with the level's Haar measure. -/
def finiteOperator (U : SimilitudeTensorLevel k G S) (b : C_c(Af, ℂ)) : E →L[ℂ] E :=
  letI := d.finiteIndex
  letI := d.rightInvariant
  letI := U.finiteHaar
  compactlySupportedIntegratedAction U.finiteMeasure ((π).comp (ofFinite k G).toMonoidHom)
    (fun g => hn (ofFinite k G g)) (fun x => (hc x).continuous.comp (ofFinite k G).continuous) b

theorem tensor_operator (b : C_c(Af, ℂ)) :
    R (similitudeAdelicTensor f.arch b) = f.archOperator d * finiteOperator d U b := by
  let := d.finiteIndex
  let := d.rightInvariant
  let := U.infiniteHaar
  let := U.finiteHaar
  let s := (split k G).symm
  have hm : Measure.map s (U.infiniteMeasure.prod U.finiteMeasure) = Measure.haar := by
    erw [← U.productMeasure, Measure.map_map s.continuous.measurable (split k G).continuous.measurable]
    change Measure.map (fun x => s (split k G x)) Measure.haar = Measure.haar
    rw [show (fun x => s (split k G x)) = id from funext (split k G).symm_apply_apply, Measure.map_id]
  let F := similitudeAdelicTensor f.arch b
  have he := integrate_equiv s _ _ hm π hn (fun x => (hc x).continuous) F
  have hF : (F : A → ℂ) ∘ s = fun p => f.arch p.1 * b p.2 := by
    funext p
    change f.arch ((split k G) (s p)).1 * b ((split k G) (s p)).2 = _
    rw [(split k G).apply_symm_apply]
  rw [hF] at he
  have h := he.trans (integrate_prod U.infiniteMeasure U.finiteMeasure
    ((π).comp s.toMonoidHom) (fun p => hn (s p)) (fun x => (hc x).continuous.comp s.continuous)
    f.arch b)
  erw [integrate_eq _ _ _ _ F (F.continuous.integrable_of_hasCompactSupport F.hasCompactSupport),
    integrate_eq _ _ _ _ f.arch (f.arch.continuous.integrable_of_hasCompactSupport f.arch.hasCompactSupport),
    integrate_eq _ _ _ _ b (b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport)] at h
  exact h

/-- Only the vectors fixed by the archimedean operator are retained. -/
def archCut : E →L[ℂ] E :=
  (ContinuousLinearMap.id ℂ E - f.archOperator d).ker.starProjection

private theorem mem_fixed (x : E) :
    x ∈ (ContinuousLinearMap.id ℂ E - f.archOperator d).ker ↔ f.archOperator d x = x := by
  change x - f.archOperator d x = 0 ↔ _
  rw [sub_eq_zero, eq_comm]

theorem archOperator_cut : f.archOperator d * f.archCut d = f.archCut d := by
  ext1 x
  exact (f.mem_fixed d _).mp (Submodule.starProjection_apply_mem _ _)

private theorem commutes_finite (g : Af) :
    letI := d.finiteIndex
    letI := d.rightInvariant
    Commute (π (ofFinite k G g)) (f.archOperator d) := by
  let := d.finiteIndex
  let := d.rightInvariant
  let := U.infiniteHaar
  let ρ := (π).comp (ofInfinite k G).toMonoidHom
  have h (x : Ai) : Commute (π (ofFinite k G g)) (ρ x) := by
    change Commute (π (ofFinite k G g)) (π (ofInfinite k G x))
    apply Commute.map _ π
    change ofFinite k G g * ofInfinite k G x = ofInfinite k G x * ofFinite k G g
    simp only [ofInfinite_eq_pair, ofFinite_eq_pair, pair_mul, mul_one, one_mul]
  have he := commute_integrate U.infiniteMeasure ρ (fun x => hn (ofInfinite k G x))
    (fun y => ((hc y).continuous.comp (ofInfinite k G).continuous).aestronglyMeasurable)
    _ h f.arch
  erw [integrate_eq _ _ _ _ f.arch
    (f.arch.continuous.integrable_of_hasCompactSupport f.arch.hasCompactSupport)] at he
  exact he

theorem cut_commutes_finite (g : Af) :
    letI := d.finiteIndex
    letI := d.rightInvariant
    Commute (f.archCut d) (π (ofFinite k G g)) := by
  let := d.finiteIndex
  let := d.rightInvariant
  let ρ := (π).comp (ofFinite k G).toMonoidHom
  let K := (ContinuousLinearMap.id ℂ E - f.archOperator d).ker
  have hi (y : Af) (x z : E) : inner ℂ (ρ y x) (ρ y z) = inner ℂ x z :=
    (show E →ₗᵢ[ℂ] E from ⟨(ρ y).toLinearMap, hn (ofFinite k G y)⟩).inner_map_map x z
  have h (y : Af) (x : E) (hx : x ∈ K) : ρ y x ∈ K := by
    apply (f.mem_fixed d _).mpr
    have he : f.archOperator d (ρ y x) = ρ y (f.archOperator d x) :=
      congrArg (fun u : E →L[ℂ] E => u x) (f.commutes_finite d y).eq.symm
    rw [he, (f.mem_fixed d x).mp hx]
  exact ContinuousLinearMap.ext (IsotypicTrace.starProjection_commute ρ hi K g (h g) (h g⁻¹))

open private finiteLevelIndicator compact_finiteOpenSubgroup from
  Langlands.BaseChange.Unitary.SimilitudeFiniteSpectralProjector

private theorem finiteOperator_commutes (Y : E →L[ℂ] E)
    (hY : letI := d.finiteIndex
          letI := d.rightInvariant
          ∀ g : Af, Commute Y (π (ofFinite k G g))) (b : C_c(Af, ℂ)) :
    Commute Y (finiteOperator d U b) := by
  let := d.finiteIndex
  let := d.rightInvariant
  let := U.finiteHaar
  let ρ := (π).comp (ofFinite k G).toMonoidHom
  have he := commute_integrate U.finiteMeasure ρ (fun x => hn (ofFinite k G x))
    (fun y => ((hc y).continuous.comp (ofFinite k G).continuous).aestronglyMeasurable)
    _ hY b
  erw [integrate_eq _ _ _ _ b (b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport)] at he
  exact he

local notation "L" => finiteOperator d U (TestFunction.toCompactlySupported (finiteLevelIndicator U))

private theorem finiteLevel_mul : L * R f.global = R f.global := by
  let := d.finiteIndex
  let := d.rightInvariant
  let := U.finiteHaar
  obtain ⟨b, hb, hbi⟩ := f.exists_finiteFactor
  let bC := TestFunction.toCompactlySupported b
  have he : f.global = similitudeAdelicTensor f.arch bC := by ext x; exact hb x
  let bH : HeckeAlgebra U.finiteMeasure := b
  have hAvg : finiteLevelIndicator U * bH = bH :=
    HeckeAlgebra.normalizedIndicator_mul_of_leftInvariant U.finiteMeasure U.finiteOpenSubgroup
      (compact_finiteOpenSubgroup U) bH (fun y x => (hbi y y.2 x).1)
  have hconv : compactlySupportedMulConvolution U.finiteMeasure
      (TestFunction.toCompactlySupported (finiteLevelIndicator U)) bC = bC := by
    ext x
    exact congrArg (fun c : HeckeAlgebra U.finiteMeasure => c x) hAvg
  have hm : L * finiteOperator d U bC = finiteOperator d U bC := by
    have ht := compactlySupportedIntegratedAction_convolution U.finiteMeasure
      ((π).comp (ofFinite k G).toMonoidHom) (fun g => hn (ofFinite k G g))
      (fun x => (hc x).continuous.comp (ofFinite k G).continuous)
      (TestFunction.toCompactlySupported (finiteLevelIndicator U)) bC
    rw [hconv] at ht
    exact ht.symm
  have hcomm : Commute (f.archOperator d) L :=
    finiteOperator_commutes d _ (fun g => (f.commutes_finite d g).symm) _
  rw [he, f.tensor_operator d, ← mul_assoc, hcomm.eq.symm, mul_assoc, hm]

/-- Even when the chart's kernel condition is lost after shrinking the finite
level, the fixed archimedean projection gives a finite-rank operator. -/
theorem finiteDimensional_cut :
    FiniteDimensional ℂ (f.archCut d * R f.global).toLinearMap.range := by
  let g := similitudeAdelicTensor f.arch (TestFunction.toCompactlySupported (finiteLevelIndicator U))
  let Y := f.archCut d * R f.global
  have hcomm : Commute (f.archCut d) L := finiteOperator_commutes d _ (f.cut_commutes_finite d) _
  have hY : R g * Y = Y := by
    unfold g Y
    rw [f.tensor_operator d, mul_assoc, ← mul_assoc (L), hcomm.eq.symm,
      mul_assoc (f.archCut d), f.finiteLevel_mul d, ← mul_assoc, f.archOperator_cut d]
  let g₂ := compactlySupportedMulConvolution (Measure.haar : Measure A) g g
  have hg₂ : SimilitudeFiniteConvolutionSum k G g₂ := by
    refine ⟨1, fun _ => g, fun _ => g, fun x => ?_⟩
    rw [Fin.sum_univ_one]
    rfl
  have hClass := isTraceClass_similitudeIntegratedAction_of_finiteConvolutionSum k G i d g₂ hg₂
  have hCompact := hilbertSchmidtCompact E E (R g₂) (isHilbertSchmidt_of_isTraceClass _ hClass)
  let V := (ContinuousLinearMap.id ℂ E + -(R g₂)).ker
  let : FiniteDimensional ℂ V :=
    Langlands.Analysis.Meromorphic.RieszFredholm.finiteDimensional_ker_id_add hCompact.neg
  apply Submodule.finiteDimensional_of_le (S₂ := V)
  rintro y ⟨x, rfl⟩
  have h₂ : R g₂ * Y = Y := by
    unfold g₂
    rw [similitudeIntegratedAction_convolution, mul_assoc, hY, hY]
  have hx : R g₂ (Y x) = Y x := congrArg (fun F : E →L[ℂ] E => F x) h₂
  change Y x + -(R g₂ (Y x)) = 0
  rw [hx, add_neg_cancel]

/-- When the archimedean projection is compatible with the level, the extra
orthogonal projection acts as the identity on the range. -/
theorem cut_eq_of_projection (hG : IsConnectedReductive G)
    (a : SimilitudeArchimedeanChart (k := k) (G := G) i I n) (ha : a.AtLevel U)
    (p : SimilitudeArchimedeanSector I n) (hf : IsSimilitudeArchimedeanProjection a p f.arch) :
    f.archCut d * R f.global = R f.global := by
  obtain ⟨h, hf, hh⟩ := hf
  have hArch : f.arch = similitudeChartTensor a h p := by
    ext x
    simpa only [ContinuousMulEquiv.symm_apply_apply, similitudeChartTensor_apply]
      using hf (a.coordinates x)
  have ht := similitudeLevelProjector_mul_tensor hG d a ha p h hh f hArch
  unfold similitudeLevelProjector at ht
  rw [← hArch, f.tensor_operator d, mul_assoc, f.finiteLevel_mul d] at ht
  ext1 x
  apply Submodule.starProjection_eq_self_iff.mpr
  exact (f.mem_fixed d _).mpr (congrArg (fun F : E →L[ℂ] E => F x) ht)

end Langlands.BaseChange.Unitary.SimilitudeTensorTest

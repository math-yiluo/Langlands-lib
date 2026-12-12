import Langlands.BaseChange.Unitary.SimilitudeArchimedeanLevelAction
import Langlands.BaseChange.Unitary.SimilitudeTensorConvolutions
import Langlands.Analysis.HilbertSchmidtCompactProof
import Langlands.Analysis.Meromorphic.RieszFredholm
import Langlands.Analysis.SphericalIntegratedAction

/-! # Finite rank of the level-fixed archimedean projections -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

open AlgebraicGeometry CategoryTheory MeasureTheory
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme Langlands.Hecke Langlands.TraceFormula
open scoped CategoryTheory.MonObj CompactlySupported

namespace Langlands.BaseChange.Unitary

variable {k : Type} [Field k] [NumberField k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {S : Finset (Langlands.Global.FinitePlace k)} {U : SimilitudeTensorLevel k G S}
  {i : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G} {I : Type} [Fintype I] {n : ℕ}

local notation "A" => AdelicGroupPoints k G
local notation "Af" => FiniteAdelicGroupPoints k G
local notation "T" => Gm (Spec (CommRingCat.of k))
local notation "e" => splitTorus.gmIso (Spec (CommRingCat.of k))
local notation "E" => Lp ℂ 2 (positiveRationalQuotientHaarMeasure k G T i)
local notation "Scalars" => SimilitudeArchScalars I

private local instance : MeasurableSpace (InfiniteAdelicGroupPoints k G) := borel _
private local instance : MeasurableSpace Af := borel _
private local instance : BorelSpace (InfiniteAdelicGroupPoints k G) := ⟨rfl⟩
private local instance : BorelSpace Af := ⟨rfl⟩

/-- Adelically integrated right translation sends convolution to composition. -/
theorem similitudeIntegratedAction_convolution (d : SimilitudeTraceNormalization k G i)
    (f g : C_c(A, ℂ)) :
    similitudeIntegratedAction k G i d
        (compactlySupportedMulConvolution (Measure.haar : Measure A) f g) =
      similitudeIntegratedAction k G i d f * similitudeIntegratedAction k G i d g := by
  let := d.finiteIndex
  let := d.rightInvariant
  exact compactlySupportedIntegratedAction_convolution Measure.haar
    (haarQuotientL2BoundedRightAction k G T i d.injective PUnit e d.central)
    (norm_haarQuotientL2BoundedRightAction k G T i d.injective PUnit e d.central)
    (fun v => (haarQuotientL2OrbitMap k G T i d.injective PUnit e d.central v).continuous) f g

private theorem compact_finiteOpenSubgroup (U : SimilitudeTensorLevel k G S) :
    IsCompact (U.finiteOpenSubgroup : Set Af) := by
  convert U.compactProduct using 1
  ext x
  exact U.mem_finiteOpenSubgroup x

private def finiteLevelIndicator (U : SimilitudeTensorLevel k G S) :
    HeckeAlgebra U.finiteMeasure :=
  HeckeAlgebra.normalizedIndicator U.finiteMeasure U.finiteOpenSubgroup (compact_finiteOpenSubgroup U)

/-- The projected real test with the normalized indicator at the full finite level. -/
def similitudeLevelProjector (U : SimilitudeTensorLevel k G S)
    (a : SimilitudeArchimedeanChart (k := k) (G := G) i I n)
    (p : SimilitudeArchimedeanSector I n) (h : C_c(Scalars, ℂ)) : C_c(A, ℂ) :=
  similitudeAdelicTensor (similitudeChartTensor a h p)
    (TestFunction.toCompactlySupported (finiteLevelIndicator U))

private theorem similitudeLevelProjector_mul (hG : IsConnectedReductive G)
    (d : SimilitudeTraceNormalization k G i)
    (a : SimilitudeArchimedeanChart (k := k) (G := G) i I n) (ha : a.AtLevel U)
    (p : SimilitudeArchimedeanSector I n) (h : C_c(Scalars, ℂ))
    (hh : ∀ q : C(SimilitudeArchScalarTorus I, ℂ),
      (∫ x, h x * q (a.torus x) ∂a.measureScalar) =
        ∫ z, star (p.character z : ℂ) * q z ∂a.measureTorus)
    (b : HeckeAlgebra U.finiteMeasure)
    (hb : ∀ (y : U.finiteOpenSubgroup) (x : Af), b ((y : Af) * x) = b x) :
    similitudeIntegratedAction k G i d (similitudeLevelProjector U a p h) *
        similitudeIntegratedAction k G i d
          (similitudeAdelicTensor (similitudeChartTensor a h p) (TestFunction.toCompactlySupported b)) =
      similitudeIntegratedAction k G i d
        (similitudeAdelicTensor (similitudeChartTensor a h p) (TestFunction.toCompactlySupported b)) := by
  let := U.finiteHaar
  let := U.infiniteHaar
  let := a.measureScalarHaar
  let := a.measureTorusHaar
  let := a.measureTorusProbability
  let bC := TestFunction.toCompactlySupported b
  have hArch :
      compactlySupportedMulConvolution U.infiniteMeasure (similitudeChartTensor a h p)
          (similitudeChartTensor a h p) =
        similitudeChartTensor a (compactlySupportedMulConvolution a.measureScalar h h) p := by
    ext x
    exact (similitudeChartTensor_selfConvolution a ha h p x).symm
  have hFinite :
      compactlySupportedMulConvolution U.finiteMeasure
          (TestFunction.toCompactlySupported (finiteLevelIndicator U)) bC = bC := by
    have hAvg : finiteLevelIndicator U * b = b :=
      HeckeAlgebra.normalizedIndicator_mul_of_leftInvariant U.finiteMeasure U.finiteOpenSubgroup
        (compact_finiteOpenSubgroup U) b hb
    ext x
    exact congrArg (fun c : HeckeAlgebra U.finiteMeasure => c x) hAvg
  unfold similitudeLevelProjector
  rw [← similitudeIntegratedAction_convolution, convolution_similitudeAdelicTensor U, hArch, hFinite]
  refine ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun u => ?_
  obtain ⟨q, hq⟩ := exists_similitudeTensorMatrixWeight hG d a ha bC
    (fun y hy x => hb ⟨y, hy⟩ x) p u v
  rw [hq, hq]
  exact integral_selfConvolution_character_lift a.torus h p.character hh q

/-- A projected tensor is fixed on the left by the projector at its finite level. -/
theorem similitudeLevelProjector_mul_tensor (hG : IsConnectedReductive G)
    (d : SimilitudeTraceNormalization k G i)
    (a : SimilitudeArchimedeanChart (k := k) (G := G) i I n) (ha : a.AtLevel U)
    (p : SimilitudeArchimedeanSector I n) (h : C_c(Scalars, ℂ))
    (hh : ∀ q : C(SimilitudeArchScalarTorus I, ℂ),
      (∫ x, h x * q (a.torus x) ∂a.measureScalar) =
        ∫ z, star (p.character z : ℂ) * q z ∂a.measureTorus)
    (f : SimilitudeTensorTest k G U) (hf : f.arch = similitudeChartTensor a h p) :
    similitudeIntegratedAction k G i d (similitudeLevelProjector U a p h) *
        similitudeIntegratedAction k G i d f.global =
      similitudeIntegratedAction k G i d f.global := by
  obtain ⟨b, hb, hbi⟩ := f.exists_finiteFactor
  have hg : f.global = similitudeAdelicTensor (similitudeChartTensor a h p)
      (TestFunction.toCompactlySupported b) := by
    ext x
    rw [hb, hf, similitudeAdelicTensor_apply]
    rfl
  rw [hg]
  exact similitudeLevelProjector_mul hG d a ha p h hh b (fun y x => (hbi y y.2 x).1)

/-- A projected tensor at a fixed finite level has finite-dimensional range. -/
theorem finiteDimensional_similitudeIntegratedAction_of_projection (hG : IsConnectedReductive G)
    (d : SimilitudeTraceNormalization k G i)
    (a : SimilitudeArchimedeanChart (k := k) (G := G) i I n) (ha : a.AtLevel U)
    (p : SimilitudeArchimedeanSector I n) (f : SimilitudeTensorTest k G U)
    (hf : IsSimilitudeArchimedeanProjection a p f.arch) :
    FiniteDimensional ℂ (similitudeIntegratedAction k G i d f.global).toLinearMap.range := by
  obtain ⟨h, hf, hh⟩ := hf
  have hArch : f.arch = similitudeChartTensor a h p := by
    ext x
    simpa only [ContinuousMulEquiv.symm_apply_apply, similitudeChartTensor_apply]
      using hf (a.coordinates x)
  let g := similitudeLevelProjector U a p h
  let P := similitudeIntegratedAction k G i d g
  let R := similitudeIntegratedAction k G i d f.global
  have hPR : P * R = R := similitudeLevelProjector_mul_tensor hG d a ha p h hh f hArch
  have hPP : P * P = P :=
    similitudeLevelProjector_mul hG d a ha p h hh (finiteLevelIndicator U)
      (HeckeAlgebra.normalizedIndicator_mem_biInvariant U.finiteMeasure U.finiteOpenSubgroup
        (compact_finiteOpenSubgroup U)).1
  let g₂ := compactlySupportedMulConvolution (Measure.haar : Measure A) g g
  have hg₂ : SimilitudeFiniteConvolutionSum k G g₂ := by
    refine ⟨1, fun _ => g, fun _ => g, fun x => ?_⟩
    rw [Fin.sum_univ_one]
    rfl
  have hClass := isTraceClass_similitudeIntegratedAction_of_finiteConvolutionSum k G i d g₂ hg₂
  rw [similitudeIntegratedAction_convolution, show
    similitudeIntegratedAction k G i d g * similitudeIntegratedAction k G i d g = P from hPP] at hClass
  have hCompact := hilbertSchmidtCompact E E P (isHilbertSchmidt_of_isTraceClass P hClass)
  let V := (ContinuousLinearMap.id ℂ E + -P).ker
  let : FiniteDimensional ℂ V :=
    Langlands.Analysis.Meromorphic.RieszFredholm.finiteDimensional_ker_id_add hCompact.neg
  apply Submodule.finiteDimensional_of_le (S₂ := V)
  rintro y ⟨x, rfl⟩
  have hx : P (R x) = R x :=
    congrArg (fun F : E →L[ℂ] E => F x) hPR
  change R x + -(P (R x)) = 0
  rw [hx, add_neg_cancel]

end Langlands.BaseChange.Unitary

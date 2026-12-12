import Langlands.BaseChange.Unitary.SimilitudeScalarIdeles
import Langlands.BaseChange.Unitary.SimilitudeScalarTestPair
import Langlands.BaseChange.Unitary.SimilitudeSectorConvolution

/-! # Tensor tests in the real similitude coordinates -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

namespace Langlands.BaseChange.Unitary

open _root_.AlgebraicGeometry _root_.CategoryTheory MeasureTheory
open Langlands.Analysis Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.TraceFormula
open scoped CategoryTheory.MonObj CompactlySupported

private def compactProductPullback {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [R1Space Z]
    (e : Z ≃ₜ X × Y) (f : C_c(X, ℂ)) (g : C_c(Y, ℂ)) : C_c(Z, ℂ) := by
  refine ⟨⟨fun z => f (e z).1 * g (e z).2, ?_⟩, ?_⟩
  · exact (f.continuous.comp e.continuous.fst).mul (g.continuous.comp e.continuous.snd)
  · apply HasCompactSupport.intro
      ((f.hasCompactSupport.prod g.hasCompactSupport).image e.symm.continuous)
    intro z hz
    by_contra hne
    exact hz ⟨e z, ⟨subset_tsupport f (left_ne_zero_of_mul hne),
      subset_tsupport g (right_ne_zero_of_mul hne)⟩, e.symm_apply_apply z⟩

variable {k : Type} [Field k] [NumberField k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {S : Finset (Langlands.Global.FinitePlace k)} {U : SimilitudeTensorLevel k G S}

local notation "A∞" => InfiniteAdelicGroupPoints k G
local notation "Af" => FiniteAdelicGroupPoints k G
local notation "A" => AdelicGroupPoints k G

private local instance : MeasurableSpace A∞ := borel _
private local instance : MeasurableSpace Af := borel _
private local instance : BorelSpace A∞ := ⟨rfl⟩
private local instance : BorelSpace Af := ⟨rfl⟩

/-- Tensor a real and a finite test on the actual adelic group. -/
def similitudeAdelicTensor (a : C_c(A∞, ℂ)) (b : C_c(Af, ℂ)) : C_c(A, ℂ) :=
  compactProductPullback (split k G).toHomeomorph a b

theorem similitudeAdelicTensor_apply (a : C_c(A∞, ℂ)) (b : C_c(Af, ℂ)) (x : A) :
    similitudeAdelicTensor a b x = a (infinite k G x) * b (finite k G x) :=
  rfl

/-- Convolution of adelic tensors uses the product of the two Haar convolutions. -/
theorem convolution_similitudeAdelicTensor (U : SimilitudeTensorLevel k G S)
    (a a' : C_c(A∞, ℂ)) (b b' : C_c(Af, ℂ)) :
    letI := U.infiniteHaar
    letI := U.finiteHaar
    compactlySupportedMulConvolution (Measure.haar : Measure A)
        (similitudeAdelicTensor a b) (similitudeAdelicTensor a' b') =
      similitudeAdelicTensor (compactlySupportedMulConvolution U.infiniteMeasure a a')
        (compactlySupportedMulConvolution U.finiteMeasure b b') := by
  let := U.infiniteHaar
  let := U.finiteHaar
  let : SigmaFinite U.finiteMeasure := by infer_instance
  ext x
  simp only [similitudeAdelicTensor_apply, compactlySupportedMulConvolution_apply]
  rw [← integral_prod_mul]
  let F : A∞ × Af → ℂ := fun y =>
    (a y.1 * a' (y.1⁻¹ * infinite k G x)) * (b y.2 * b' (y.2⁻¹ * finite k G x))
  change _ = ∫ y, F y ∂U.infiniteMeasure.prod U.finiteMeasure
  rw [← U.productMeasure]
  let E := (split k G).toHomeomorph.toMeasurableEquiv
  change _ = ∫ y, F y ∂Measure.map E Measure.haar
  rw [integral_map_equiv E F]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y => by
    change (a (infinite k G y) * b (finite k G y)) *
        (a' (infinite k G (y⁻¹ * x)) * b' (finite k G (y⁻¹ * x))) =
      (a (infinite k G y) * a' ((infinite k G y)⁻¹ * infinite k G x)) *
        (b (finite k G y) * b' ((finite k G y)⁻¹ * finite k G x))
    simp only [map_mul, map_inv]
    ring

/-- Replace the real factor by a single self-convolution while retaining
the Schwartz–Bruhat factors at all finite places. -/
def SimilitudeTensorTest.withArchSelfConvolution (f : SimilitudeTensorTest k G U)
    (a b : C_c(A∞, ℂ))
    (hb : ∀ x, a x = ∫ y, b y * b (y⁻¹ * x) ∂U.infiniteMeasure) :
    SimilitudeTensorTest k G U := by
  let V := fun v => (U.level v).toSubgroup
  let K := finiteTensorTail k G S V
  have ho : IsOpen (K : Set Af) :=
    Subgroup.isOpen_mono (H₁ := U.finiteOpenSubgroup.toSubgroup) (H₂ := K)
      (fun x hx v _ => (U.mem_finiteOpenSubgroup x).mp hx v) U.finiteOpenSubgroup.isOpen
  have hc : IsClopen (K : Set Af) := ⟨Subgroup.isClosed_of_isOpen K ho, ho⟩
  let g := finiteSchwartzTensor k G S V hc U.compactProduct f.atFinite
  let g₀ : C_c(Af, ℂ) := ⟨⟨g, g.locallyConstant.continuous⟩, g.hasCompactSupport⟩
  refine
    { f with
      arch := a
      global := similitudeAdelicTensor a g₀
      tensor := ?_
      archConvolutions := ⟨1, fun _ => b, fun _ => b, ?_⟩ }
  · intro x
    change a (infinite k G x) * g (finite k G x) = _
    rw [finiteSchwartzTensor_apply_finite]
    rfl
  · intro x
    simpa only [Fin.sum_univ_one] using hb x

variable {i : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G} {I : Type} [Fintype I] {n : ℕ}

local notation "Scalars" => SimilitudeArchScalars I
local notation "CompactFactors" => SimilitudeArchCompact I n

/-- A compactly supported scalar factor times a compact character projector
defines a continuous compactly supported real test. -/
def similitudeChartTensor (a : SimilitudeArchimedeanChart (k := k) (G := G) i I n)
    (h : C_c(Scalars, ℂ)) (p : SimilitudeArchimedeanSector I n) : C_c(A∞, ℂ) :=
  compactProductPullback a.coordinates.toHomeomorph h
    (CompactlySupportedContinuousMap.continuousMapEquiv
      ⟨p.compactProjector, p.continuous_compactProjector⟩)

theorem similitudeChartTensor_apply (a : SimilitudeArchimedeanChart (k := k) (G := G) i I n)
    (h : C_c(Scalars, ℂ)) (p : SimilitudeArchimedeanSector I n) (x : A∞) :
    similitudeChartTensor a h p x =
      h (a.coordinates x).1 * p.compactProjector (a.coordinates x).2 :=
  rfl

private theorem integral_chart (a : SimilitudeArchimedeanChart (k := k) (G := G) i I n)
    (ha : a.AtLevel U)
    (F : Scalars × CompactFactors → ℂ) :
    (∫ x, F (a.coordinates x) ∂U.infiniteMeasure) =
      ∫ y, F y ∂a.measureScalar.prod a.measureCompact := by
  obtain ⟨hm, _⟩ := ha
  let e := a.coordinates.toHomeomorph.toMeasurableEquiv
  calc
    _ = ∫ y, F y ∂Measure.map e U.infiniteMeasure := (integral_map_equiv e F).symm
    _ = _ := congrArg (fun measure => ∫ y, F y ∂measure) hm

/-- A weighted real tensor integral separates first into the compact integral and
then into the positive scalar integral. -/
theorem integral_similitudeChartTensor_mul
    (a : SimilitudeArchimedeanChart (k := k) (G := G) i I n) (ha : a.AtLevel U)
    (h : C_c(Scalars, ℂ)) (p : SimilitudeArchimedeanSector I n)
    (w : Scalars × CompactFactors → ℂ) (hw : Continuous w) :
    (∫ x, similitudeChartTensor a h p x * w (a.coordinates x) ∂U.infiniteMeasure) =
      ∫ y, h y * (∫ z, p.compactProjector z * w (y, z) ∂a.measureCompact) ∂a.measureScalar := by
  let := a.measureScalarHaar
  let := a.measureCompactHaar
  let F : Scalars × CompactFactors → ℂ := fun z => h z.1 * p.compactProjector z.2 * w z
  have hF : Continuous F :=
    ((h.continuous.comp continuous_fst).mul (p.continuous_compactProjector.comp continuous_snd)).mul hw
  have hs : HasCompactSupport F := by
    refine HasCompactSupport.intro (h.hasCompactSupport.prod isCompact_univ) fun z hz => ?_
    dsimp only [F]
    rw [image_eq_zero_of_notMem_tsupport (fun h₀ => hz ⟨h₀, Set.mem_univ _⟩), zero_mul, zero_mul]
  simp only [similitudeChartTensor_apply]
  rw [integral_chart a ha F, integral_prod F (hF.integrable_of_hasCompactSupport hs)]
  simp only [F, mul_assoc, integral_const_mul]

private theorem integral_similitudeChartTensor_convolution
    (a : SimilitudeArchimedeanChart (k := k) (G := G) i I n) (ha : a.AtLevel U)
    (h h' : C_c(Scalars, ℂ)) (p r : SimilitudeArchimedeanSector I n) (x : A∞) :
    (∫ y, similitudeChartTensor a h p y * similitudeChartTensor a h' r (y⁻¹ * x) ∂U.infiniteMeasure) =
      (∫ y, h y * h' (y⁻¹ * (a.coordinates x).1) ∂a.measureScalar) *
        Hecke.convolutionIntegral a.measureCompact p.compactProjector r.compactProjector
          (a.coordinates x).2 := by
  let z := a.coordinates x
  let F (y : Scalars × CompactFactors) :=
    (h y.1 * h' (y.1⁻¹ * z.1)) * (p.compactProjector y.2 * r.compactProjector (y.2⁻¹ * z.2))
  let := a.measureScalarHaar
  let := a.measureCompactHaar
  calc
    _ = ∫ y, F (a.coordinates y) ∂U.infiniteMeasure := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun y => by
        simp only [F, z, similitudeChartTensor_apply, map_mul, map_inv, Prod.fst_mul, Prod.snd_mul,
          Prod.fst_inv, Prod.snd_inv]
        ring
    _ = ∫ y, F y ∂a.measureScalar.prod a.measureCompact := integral_chart a ha F
    _ = _ := integral_prod_mul (fun y : Scalars => h y * h' (y⁻¹ * z.1))
      (fun y : CompactFactors => p.compactProjector y * r.compactProjector (y⁻¹ * z.2))

/-- The scalar self-convolution tensored with a projector is the
self-convolution of the corresponding real test. -/
theorem similitudeChartTensor_selfConvolution
    (a : SimilitudeArchimedeanChart (k := k) (G := G) i I n) (ha : a.AtLevel U)
    (h : C_c(Scalars, ℂ)) (p : SimilitudeArchimedeanSector I n) (x : A∞) :
    letI := a.measureScalarHaar
    similitudeChartTensor a (compactlySupportedMulConvolution a.measureScalar h h) p x =
      ∫ y, similitudeChartTensor a h p y * similitudeChartTensor a h p (y⁻¹ * x) ∂U.infiniteMeasure := by
  let := a.measureScalarHaar
  let := a.measureCompactHaar
  let := a.measureCompactProbability
  rw [integral_similitudeChartTensor_convolution a ha,
    convolution_compactProjector_self a.measureCompact p,
    similitudeChartTensor_apply, compactlySupportedMulConvolution_apply]

/-- Real tests in distinct compact sectors convolve to zero. -/
theorem similitudeChartTensor_convolution_eq_zero
    (a : SimilitudeArchimedeanChart (k := k) (G := G) i I n) (ha : a.AtLevel U)
    (h h' : C_c(Scalars, ℂ)) (p r : SimilitudeArchimedeanSector I n)
    (hp : p.compactProjector ≠ r.compactProjector) :
    letI := U.infiniteHaar
    compactlySupportedMulConvolution U.infiniteMeasure (similitudeChartTensor a h p)
      (similitudeChartTensor a h' r) = 0 := by
  let := U.infiniteHaar
  let := a.measureCompactHaar
  let := a.measureCompactProbability
  ext x
  rw [compactlySupportedMulConvolution_apply, integral_similitudeChartTensor_convolution a ha,
    convolution_compactProjector_eq_zero_of_ne a.measureCompact p r hp]
  simp

end Langlands.BaseChange.Unitary

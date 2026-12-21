import Langlands.Covering.KazhdanPatterson.KPTraceDoubleLinear
import Langlands.Covering.KazhdanPatterson.KPTraceComplexLinearPowers

/-! # Detecting a spherical source with the degree-two powers -/

noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false
namespace Langlands.KazhdanPatterson.KPArchRadial
open KTheory NumberField Global Automorphic Langlands.TraceFormula
open _root_.MeasureTheory _root_.MeasureTheory.Measure
open ArchimedeanGL ArchimedeanUnitary KPTraceCoverData ComplexPlace
open NumberField.InfinitePlace.Completion
open scoped Classical Matrix.Norms.Operator

variable {K : Type} [Field K] [NumberField K]
local notation "I" => NumberField.InfinitePlace K
section Place
variable {r : ℕ} (v : NumberField.InfinitePlace K)
local notation "L" => (GeneralLinear r v.Completion)

/-- Degree-two radial height in the complexification at an arbitrary infinite place. -/
def doubleHeight (x : L) : ℝ := radialHeight 2 (kpInfiniteComplexify r v x).val

omit [NumberField K] in
theorem continuous_doubleHeight : Continuous (doubleHeight (r := r) v) := by
  have hc : Continuous fun g : L => (kpInfiniteComplexify r v g).val :=
    Units.continuous_val.comp (isClosedEmbedding_kpInfiniteComplexify r v).continuous
  rw [continuous_iff_continuousAt]
  intro x
  exact (contDiffAt_radialHeight 2 (kpInfiniteComplexify r v x).isUnit).continuousAt.comp
    (f := fun g : L => (kpInfiniteComplexify r v g).val) (x := x) hc.continuousAt

variable [MeasurableSpace (GeneralLinear r ℝ)] [BorelSpace (GeneralLinear r ℝ)]
  (μ : Measure (GeneralLinear r ℝ)) [μ.IsHaarMeasure]
  [MeasurableSpace (GeneralLinear r ℂ)] [BorelSpace (GeneralLinear r ℂ)]
  (ν : Measure (GeneralLinear r ℂ)) [ν.IsHaarMeasure]

theorem doubleLinearPower_initial (R : ℝ) (x : L) :
    let z := doubleLinearPower μ ν v R 0 x
    (0 ≤ z.re ∧ z.im = 0) ∧ (doubleHeight v x < R → 0 < z.re) ∧
      (z ≠ 0 → doubleHeight v x < R) := by
  by_cases hv : v.IsReal
  · rw [doubleLinearPower_real μ ν hv]
    let g := realLinearModel hv r x
    have he : kpInfiniteComplexify r v x = complexifyRealGL g := by
      apply Units.ext
      ext i j
      change extensionEmbedding v (x.val i j) = ((ringEquivRealOfIsReal hv (x.val i j) : ℝ) : ℂ)
      rw [← extensionEmbeddingOfIsReal_apply hv, ringEquivRealOfIsReal_apply]
    rw [doubleHeight,he]
    refine ⟨realSource_nonneg R g,realSource_pos g,fun hn => ?_⟩
    by_contra! hle
    apply hn
    change realSourceMatrix R (complexifyRealGL g).val = 0
    rw [realSourceMatrix,radialCutoff,ite_eq_left (complexifyRealGL g).isUnit,
      Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hle), Complex.ofReal_zero, smul_zero]
  · have hv' := InfinitePlace.not_isReal_iff_isComplex.mp hv
    rw [doubleLinearPower_complex μ ν hv']
    let g := linearModel hv' r x
    have he : kpInfiniteComplexify r v x = g := rfl
    rw [doubleHeight,he]
    refine ⟨weightedRadialCutoff_nonneg (NeZero.pos 2) R g.isUnit,
      weightedRadialCutoff_pos (NeZero.pos 2) g.isUnit,fun hn => ?_⟩
    by_contra! hle
    apply hn
    change weightedRadialCutoff 2 R g.val = 0
    rw [weightedRadialCutoff,radialCutoff,ite_eq_left g.isUnit,
      Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hle), Complex.ofReal_zero, smul_zero]

theorem exists_doubleLinearPower_support {W : Set L} (ho : IsOpen W)
    (hw : kpInfiniteCompactAt r v ⊆ W) :
    ∃ R : ℝ, 0 < (doubleLinearPower μ ν v R 0 1).re ∧
      Function.support (doubleLinearPower μ ν v R 0) ⊆ W := by
  have h1 (R : ℝ) (hR : 2 * (r : ℝ) < R) := (doubleLinearPower_initial v μ ν R 1).2.1
    (by rw [doubleHeight, map_one, Units.val_one, radialHeight_one]; exact hR)
  let C := 2 * (r : ℝ) + 1
  have hC : 2 * (r : ℝ) < C := lt_add_one _
  let D := tsupport (doubleLinearPower μ ν v C 0) \ W
  have hd : IsCompact D := (doubleLinearPower_input μ ν v C 0).2.1.isCompact.diff ho
  have hin (x : L) (hx : doubleHeight v x < C) (hxw : x ∉ W) : x ∈ D := by
    refine ⟨subset_tsupport _ ?_,hxw⟩
    intro hz
    exact ((doubleLinearPower_initial v μ ν C x).2.1 hx).ne' (by rw [hz,Complex.zero_re])
  rcases D.eq_empty_or_nonempty with he | hn
  · refine ⟨C,h1 C hC,fun x hx => ?_⟩
    by_contra hxw
    exact (Set.notMem_empty x) (he ▸ hin x ((doubleLinearPower_initial v μ ν C x).2.2 hx) hxw)
  obtain ⟨y,hy,hmin⟩ := hd.exists_isMinOn hn (continuous_doubleHeight v).continuousOn
  have ht : 2 * (r : ℝ) < doubleHeight v y := by
    by_contra! hle
    exact hy.2 (hw ((mem_kpInfiniteCompactAt_iff v y).mpr
      (unitary_of_radialHeight_le (NeZero.pos 2) (kpInfiniteComplexify r v y).isUnit hle)))
  refine ⟨min (doubleHeight v y) C, h1 _ (lt_min ht hC),fun x hx => ?_⟩
  by_contra hxw
  obtain ⟨hyx,hxc⟩ := lt_min_iff.mp ((doubleLinearPower_initial v μ ν _ x).2.2 hx)
  exact hyx.not_ge (hmin (hin x hxc hxw))
end Place

section Tensor
variable {r : ℕ}
local notation "G" => InfiniteAdelicGL K (r+1)
local notation "L" => fun v : I => GeneralLinear (r+1) (placeCompletion K (.inr v))
local notation "λ₀" => leftHaarMeasure K (r+1)
private local instance {F : Type} [CommRing F] [TopologicalSpace F] (k : ℕ) :
    MeasurableSpace (GeneralLinear k F) := borel _
private local instance {F : Type} [CommRing F] [TopologicalSpace F] (k : ℕ) :
    BorelSpace (GeneralLinear k F) := ⟨rfl⟩
private local instance : SecondCountableTopology G := infiniteGL_secondCountableTopology K (r+1)
variable [MeasurableSpace (GeneralLinear (r+1) ℝ)] [BorelSpace (GeneralLinear (r+1) ℝ)]
  (μ : Measure (GeneralLinear (r+1) ℝ)) [μ.IsHaarMeasure]
  [MeasurableSpace (GeneralLinear (r+1) ℂ)] [BorelSpace (GeneralLinear (r+1) ℂ)]
  (ν : Measure (GeneralLinear (r+1) ℂ)) [ν.IsHaarMeasure]

/-- The product of the linear tests at all infinite places. -/
def doubleLinearTensor (R : I → ℝ) (j : ℕ) (x : G) : ℂ :=
  ∏ v, doubleLinearPower μ ν v (R v) j (infiniteCoordinates K (r+1) x v)

theorem doubleLinearTensor_scaled :
    ∃ a : ℝ, ∀ R : I → ℝ, IsScaledPowerFamily λ₀ (doubleLinearTensor μ ν R) a := by
  have hl (v : I) := kpTrace_place_topology K (r+1) (.inr v)
  have : ∀ v : I, T2Space ((L) v) := fun v => (hl v).1
  have : ∀ v : I, LocallyCompactSpace ((L) v) := fun v => (hl v).2.1
  have : ∀ v : I, SecondCountableTopology ((L) v) := fun v => (hl v).2.2
  let e := (infiniteCoordinates K (r+1)).symm
  have : LocallyCompactSpace G := e.toHomeomorph.locallyCompactSpace_iff.mp inferInstance
  let η : ∀ v : I, Measure ((L) v) := fun _ => haar
  have : ∀ v : I, IsHaarMeasure (η v) := fun _ => by unfold η; infer_instance
  obtain ⟨d, _, hd⟩ := exists_scaled_tensor e.toMonoidHom η λ₀ e.toHomeomorph.isProperMap e.surjective
  choose a ha using fun v : I => doubleLinearPower_scaled μ ν v (η v)
  refine ⟨d * ∏ v, a v, fun R => hd _ _ a (fun v => ha v (R v)) ?_⟩
  intro j x
  exact Finset.prod_congr rfl fun v _ => congrArg (doubleLinearPower μ ν v (R v) j)
    (congrFun (e.symm_apply_apply x) v)

/-- The linear tensor as a smooth compact kernel. -/
def doubleLinearKernel (R : I → ℝ) (j : ℕ) : SmoothCompactKernel K (r+1) := by
  have hsm : doubleLinearTensor μ ν R j ∈ smoothFunctions K (r+1) :=
    prod_mem_archimedeanSmoothFunctions Finset.univ
      (fun v : I => fun y : G => doubleLinearPower μ ν v (R v) j
        (Matrix.GeneralLinearGroup.map (kpInfiniteAdeleEval v) y))
      (fun v _ => (doubleLinearPower_input μ ν v (R v) j).2.2)
  refine ⟨⟨_,hsm⟩,?_⟩
  obtain ⟨a,ha⟩ := doubleLinearTensor_scaled (K := K) μ ν
  obtain ⟨hp,hc,hs,_,he⟩ := ha R
  have h := (positiveConvolutionPower_continuous_hasCompactSupport λ₀ hc hs j).2
  rw [he] at h
  have hn := pow_ne_zero j (Complex.ofReal_ne_zero.mpr hp.ne')
  apply HasCompactSupport.intro h.isCompact
  intro x hx
  by_contra hx'
  exact hx (subset_tsupport _ (mul_ne_zero hn hx'))

variable [CompactSpace (AdeleQuotient K)]

theorem exists_doubleLinearPowers (S : KPLinearIndex K r)
    (hs : IsCuspidalRealizationSphericalAtInfinity S.val) :
    ∃ (R : I → ℝ) (a : ℝ), KPTraceLinearPowers S (doubleLinearKernel μ ν R) a := by
  obtain ⟨x,hx,hfix⟩ := kpLinearInfiniteRepresentation_spherical S hs
  obtain ⟨U,ho,hU,hd⟩ := exists_positive_detection_nhds (kpLinearInfiniteRepresentation S)
    (kpLinearInfiniteRepresentation_irreducible S).1 (kpLinearInfiniteOperator S)
    (kpLinearInfiniteOperator_integrated S) x hx hfix
  obtain ⟨W,hw,hwu⟩ := exists_kpInfiniteCompactAt_nhds ho hU
  choose R h1 hsupp using fun v => exists_doubleLinearPower_support v μ ν (hw v).1 (hw v).2
  obtain ⟨a,ha⟩ := doubleLinearTensor_scaled (K := K) μ ν
  have hr (y : G) : doubleLinearTensor μ ν R 0 y =
      ((∏ v, (doubleLinearPower μ ν v (R v) 0 (infiniteCoordinates K (r+1) y v)).re : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun v _ => Complex.ext rfl
      (doubleLinearPower_initial v μ ν (R v) _).1.2
  refine ⟨R,a,ha R,hd _ ?_ ?_ ?_⟩
  · intro y hy
    change doubleLinearTensor μ ν R 0 y ≠ 0 at hy
    apply hwu y
    intro v
    have hv := (Finset.prod_ne_zero_iff.mp hy) v (Finset.mem_univ v)
    have he : infiniteAdelicGLCoordinates K (r+1) y v = infiniteCoordinates K (r+1) y v :=
      Units.ext (Matrix.ext fun _ _ => rfl)
    rw [he]
    exact hsupp v hv
  · change 0 < (doubleLinearTensor μ ν R 0 1).re
    rw [hr,Complex.ofReal_re,map_one]
    exact Finset.prod_pos fun v _ => h1 v
  · intro y
    change 0 ≤ (doubleLinearTensor μ ν R 0 y).re ∧ (doubleLinearTensor μ ν R 0 y).im = 0
    rw [hr]
    exact ⟨Finset.prod_nonneg fun v _ => (doubleLinearPower_initial v μ ν (R v) _).1.1,rfl⟩

end Tensor
end Langlands.KazhdanPatterson.KPArchRadial

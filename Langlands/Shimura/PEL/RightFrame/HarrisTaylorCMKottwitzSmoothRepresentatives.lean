import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzMultiplierOneModel
import Langlands.Shimura.Unitary.HarrisUnitaryRealQuotientDifferential

/-! # Gluing the real level-slice representatives -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

open NumberField MeasureTheory Set Filter Topology
open Langlands.Analysis Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.Global.LeftCosetSpace
open scoped Classical

namespace Langlands.Shimura.KottwitzGlobal

private theorem glue_ae_continuous {X ι : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [μ.IsOpenPosMeasure]
    (s : ι → Set X) (hs : ∀ i, IsOpen (s i)) (hcover : ∀ x, ∃ i, x ∈ s i)
    (w : X → ℂ) (r : ι → X → ℂ) (hc : ∀ i, ContinuousOn (r i) (s i))
    (hr : ∀ i, r i =ᵐ[μ.restrict (s i)] w) :
    ∃ F : C(X, ℂ), (F : X → ℂ) =ᵐ[μ] w ∧ ∀ i, EqOn F (r i) (s i) := by
  have hr' (i : ι) : ∀ᵐ x ∂μ, x ∈ s i → r i x = w x :=
    (ae_restrict_iff' (hs i).measurableSet).mp (hr i)
  have hcompat (i j : ι) : EqOn (r i) (r j) (s i ∩ s j) := by
    have hij := (hs i).inter (hs j)
    refine Measure.eqOn_open_of_ae_eq (μ := μ) ((ae_restrict_iff' hij.measurableSet).mpr ?_) hij
      ((hc i).mono inter_subset_left) ((hc j).mono inter_subset_right)
    filter_upwards [hr' i, hr' j] with x hi hj hx
    exact (hi hx.1).trans (hj hx.2).symm
  let F (x : X) := r (Classical.choose (hcover x)) x
  have hF (i : ι) : EqOn F (r i) (s i) :=
    fun x hx => hcompat _ i ⟨Classical.choose_spec (hcover x), hx⟩
  have hFc : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro x
    obtain ⟨i, hi⟩ := hcover x
    have hn := (hs i).mem_nhds hi
    refine ((hc i).continuousAt hn).congr ?_
    filter_upwards [hn] with y hy
    exact (hF i hy).symm
  refine ⟨⟨F, hFc⟩, ?_, hF⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover s hs
    (fun x _ => mem_iUnion.mpr (hcover x))
  filter_upwards [(eventually_all_finset t).mpr (fun i _ => hr' i)] with x hx
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (ht (mem_univ x))
  exact (hF i hxi).trans (hx i hi hxi)

private theorem glue_ae_continuous_openEmbedding {X ι : Type*} {Y : ι → Type*}
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [∀ i, TopologicalSpace (Y i)] [∀ i, MeasurableSpace (Y i)] [∀ i, BorelSpace (Y i)]
    (μ : Measure X) [μ.IsOpenPosMeasure] (p : ∀ i, Y i → X)
    (hp : ∀ i, IsOpenEmbedding (p i)) (hcover : ∀ x, ∃ i, x ∈ range (p i))
    (w : X → ℂ) (r : ∀ i, C(Y i, ℂ))
    (hr : ∀ i, (r i : Y i → ℂ) =ᵐ[μ.comap (p i)] w ∘ p i) :
    ∃ F : C(X, ℂ), (F : X → ℂ) =ᵐ[μ] w ∧ ∀ i y, F (p i y) = r i y := by
  let e (i : ι) := (hp i).isEmbedding.toHomeomorph
  let r' (i : ι) (x : X) := if hx : x ∈ range (p i) then r i ((e i).symm ⟨x, hx⟩) else 0
  have hrp (i : ι) (y : Y i) : r' i (p i y) = r i y := by
    change (if hx : p i y ∈ range (p i) then r i ((e i).symm ⟨p i y, hx⟩) else 0) = _
    rw [dite_eq_left (mem_range_self y)]
    exact congrArg (r i) ((e i).symm_apply_apply y)
  have hrc (i : ι) : ContinuousOn (r' i) (range (p i)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have he : (range (p i)).domRestrict (r' i) = (r i : Y i → ℂ) ∘ (e i).symm := by
      funext z
      obtain ⟨y, rfl⟩ := (e i).surjective z
      exact (hrp i y).trans (congrArg (r i) ((e i).symm_apply_apply y)).symm
    rw [he]
    exact (r i).continuous.comp (e i).symm.continuous
  have hra (i : ι) : r' i =ᵐ[μ.restrict (range (p i))] w := by
    let hm := (hp i).measurableEmbedding
    rw [← hm.map_comap μ, show (r' i =ᵐ[Measure.map (p i) (μ.comap (p i))] w) ↔
      ∀ᵐ y ∂μ.comap (p i), r' i (p i y) = w (p i y) from hm.ae_map_iff]
    filter_upwards [hr i] with y hy
    exact (hrp i y).trans hy
  obtain ⟨F, hF, hlocal⟩ := glue_ae_continuous μ (fun i => range (p i))
    (fun i => (hp i).isOpen_range) hcover w r' hrc hra
  exact ⟨F, hF, fun i y => (hlocal i (mem_range_self y)).trans (hrp i y)⟩

open KottwitzReal

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [_root_.Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

private local instance : Fintype (E →+* ℝ) := Fintype.ofFinite _

local notation "σ" => D.rationalInvolution
local notation "G₁" => normOne D.rationalInvolution
local notation "Gf" => AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution
local notation "U" => normOneMultiplierOne D.rationalInvolution
local notation "Λ" => rationalSubgroup D.rationalInvolution
local notation "Q" => LeftQuotient (rationalSubgroup D.rationalInvolution)
local notation "η" => ContinuousMulEquiv.refl (normOne D.rationalInvolution)
local notation "I" => E →+* ℝ
local notation "e" => harrisNormOneMultiplierOneChart D C

attribute [local instance high] Langlands.BaseChange.leftQuotientMeasurableSpace
attribute [local instance] Langlands.BaseChange.leftQuotient_borelSpace

private local instance : MeasurableSpace Gf := borel Gf
private local instance : BorelSpace Gf := ⟨rfl⟩

variable (μH : Measure (QuotientPoints D.rationalInvolution))
  (ν : Measure (LeftQuotient (rationalSubgroup D.rationalInvolution)))
  (hν : IsCompatible (rationalSubgroup D.rationalInvolution) μH Measure.count ν)
  (J : OpenSubgroup (AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution))
  [T2Space (QuotientPoints D.rationalInvolution)]
  [DiscreteTopology (rationalSubgroup D.rationalInvolution)]
  [CompactSpace (LeftQuotient (rationalSubgroup D.rationalInvolution))]
  [SecondCountableTopology (AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution)]
  [LocallyCompactSpace (AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution)]

local notation "V" => Lp ℂ 2 ν
local notation "Δ₀" => levelSliceSubgroup σ η J
local notation "Δᵤ" => multiplierOneSliceMatrixSubgroup D C J
local notation "M₀" => multiplierOneSliceMatrixModel D C μH ν hν J
local notation "R" => multiplierOneSliceRestriction σ ν J
local notation "q" => multiplierOneSliceChart D C J
local notation "νx" => fun x => levelSliceMeasure σ η J x ν

set_option maxHeartbeats 1500000 in
/-- Smooth matrix representatives on the multiplier-one orbits glue to a continuous
representative on the adelic quotient with the same pointwise orbit formulas. -/
theorem exists_continuous_of_multiplierOneSliceRepresentatives (hJ : IsCompact (J : Set Gf))
    (w : V) (hw : w ∈ quotientLevelFixed σ μH ν hν J.toSubgroup)
    (f : ∀ (x : Gf) (y : G₁), harrisUnitarySmoothQuotient n I C.distinguished (Δᵤ x y))
    (hf : ∀ x y, (M₀ hJ x y).quotientL2.smoothEmbedding (f x y) =
      (M₀ hJ x y).transport (R x y w)) :
    ∃ g : C(Q, ℂ), (g : Q → ℂ) =ᵐ[ν] w ∧ ∀ (x : Gf) (y : G₁) (u : U),
      g (mk Λ (y * u.val, x)) = (f x y).val (mk (Δᵤ x y) (e u)) := by
  let : ν.IsOpenPosMeasure := hν.isOpenPosMeasure
  let adj (x : Gf) := (levelSliceEmbedding σ η J x ν).toContinuousLinearMap.adjoint w
  have hs (x : Gf) : ∃ g : C(LeftQuotient (Δ₀ x), ℂ),
      (g : LeftQuotient (Δ₀ x) → ℂ) =ᵐ[νx x] adj x ∧
      ∀ (y : G₁) (u : U), g (mk (Δ₀ x) (y * u.val)) = (f x y).val (mk (Δᵤ x y) (e u)) := by
    let : CompactSpace (LeftQuotient (Δ₀ x)) := compactSpace_levelSliceQuotient σ η J x
    let : (νx x).IsOpenPosMeasure := isOpenPosMeasure_levelSliceMeasure σ η J x ν
    let p (y : G₁) :
        LeftQuotient (multiplierOneSliceSubgroup σ J x y) → LeftQuotient (Δ₀ x) :=
      openSubgroupOrbitMap (Δ₀ x) U y
    have hp (y : G₁) : IsOpenEmbedding (p y) :=
      isOpenEmbedding_openSubgroupOrbitMap (Δ₀ x) U y
    have hcover (z : LeftQuotient (Δ₀ x)) : ∃ y : G₁, z ∈ range (p y) := by
      obtain ⟨y, rfl⟩ := mk_surjective (Δ₀ x) z
      refine ⟨y, mk _ 1, ?_⟩
      exact (openSubgroupOrbitMap_mk (Δ₀ x) U y 1).trans (congrArg (mk (Δ₀ x)) (by simp))
    let r (y : G₁) : C(LeftQuotient (multiplierOneSliceSubgroup σ J x y), ℂ) :=
      ⟨(f x y).val ∘ q x y, (continuous_harrisUnitarySmoothQuotient (Δᵤ x y) (f x y)).comp
        (q x y).continuous⟩
    have hr (y : G₁) : (r y : _ → ℂ) =ᵐ[(νx x).comap (p y)] adj x ∘ p y := by
      let M := M₀ hJ x y
      have ha := M.quotientL2.smoothEmbedding_apply (f x y)
      rw [hf x y] at ha
      have hae := ha.symm.trans (M.transport_coeFn (R x y w))
      have hq : MeasurePreserving (q x y) ((νx x).comap (p y)) M.quotientL2.measure := by
        refine ⟨(q x y).continuous.measurable, ?_⟩
        change Measure.map (q x y) (multiplierOneSliceMeasure σ ν J x y) = _
        rw [← M.chart_inverse_preserves.map_eq, Measure.map_map (q x y).continuous.measurable
          (q x y).symm.continuous.measurable, (q x y).self_comp_symm, Measure.map_id]
      have he := coeFn_l2Pullback ((hp y).measurableEmbedding) (νx x) (adj x)
      filter_upwards [hq.quasiMeasurePreserving.ae_eq_comp hae, he] with z h1 h2
      change (f x y).val (q x y z) = adj x (p y z)
      change (f x y).val (q x y z) = R x y w ((q x y).symm (q x y z)) at h1
      exact h1.trans ((congrArg (fun z => R x y w z) ((q x y).symm_apply_apply z)).trans h2)
    obtain ⟨g, hg, hloc⟩ := glue_ae_continuous_openEmbedding (νx x) p hp hcover (adj x) r hr
    refine ⟨g, hg, fun y u => ?_⟩
    have hu := hloc y (mk (multiplierOneSliceSubgroup σ J x y) u)
    change g (p y (mk _ u)) = (f x y).val (q x y (mk _ u)) at hu
    rwa [show p y (mk _ u) = mk (Δ₀ x) (y * u.val) from
      openSubgroupOrbitMap_mk (Δ₀ x) U y u] at hu
  choose g hga hgloc using hs
  let r (x : Gf) := (g x : LeftQuotient (Δ₀ x) → ℂ) ∘ levelSliceProj σ η J x
  have hrc (x : Gf) : ContinuousOn (r x) (levelSlice σ J x) :=
    (g x).continuous.comp_continuousOn (continuousOn_levelSliceProj σ η J x)
  have hra (x : Gf) : r x =ᵐ[ν.restrict (levelSlice σ J x)] w := by
    have hga' := (measurePreserving_levelSliceProj σ η J x ν).quasiMeasurePreserving.ae_eq_comp (hga x)
    have hEmb := (levelSliceEmbedding_coeFn σ η J x ν (adj x)).symm.trans
      (levelSliceEmbedding_adjoint_coeFn σ μH ν hν J hJ x w hw)
    refine hga'.trans ?_
    apply (ae_restrict_iff' (isOpen_levelSlice σ J x).measurableSet).mpr
    filter_upwards [hEmb] with z hz hzU
    rwa [indicator_of_mem hzU, indicator_of_mem hzU] at hz
  have hcover (z : Q) : ∃ x : Gf, z ∈ levelSlice σ J x := by
    obtain ⟨p, rfl⟩ := mk_surjective Λ z
    exact ⟨p.2, p, by simp [levelSliceSource], rfl⟩
  obtain ⟨k, hk, hkloc⟩ := glue_ae_continuous ν (levelSlice σ J) (isOpen_levelSlice σ J)
    hcover w r hrc hra
  refine ⟨k, hk, fun x y u => ?_⟩
  have hx : mk Λ (y * u.val, x) ∈ levelSlice σ J x :=
    ⟨_, mk_symm_mem_levelSliceSource σ η J x (y * u.val), rfl⟩
  refine (hkloc x hx).trans ?_
  change g x (levelSliceProj σ η J x (mk Λ (y * u.val, x))) = (f x y).val (mk (Δᵤ x y) (e u))
  rw [show levelSliceProj σ η J x (mk Λ (y * u.val, x)) = mk (Δ₀ x) (y * u.val) from
    levelSliceProj_mk_symm σ η J x (y * u.val)]
  exact hgloc x y u

end Langlands.Shimura.KottwitzGlobal

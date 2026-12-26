import Langlands.Stabilization.Ordinary.Spectral.NormOneDetectionProof
import Langlands.Stabilization.Ordinary.Spectral.NormOneSquareProof
import Langlands.Stabilization.Ordinary.Spectral.VisibleClasses

/-! Detecting all members of a discrete fibre with one ordinary test. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open AlgebraicGeometry CategoryTheory MeasureTheory NumberField Set Filter
open scoped CategoryTheory.MonObj CompactlySupported Topology
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions Langlands.TraceFormula.Ordinary
open Langlands.Stabilization.Global Langlands.Analysis.OperatorIdeals

namespace Langlands.Stabilization.Ordinary.Spectral

open NormOneDetectionProof

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]

local notation "H" => normOneSubgroup F G
local notation "B" => AdelicGroupPoints F G

/-- A normalized matrix coefficient common to a family on an open
subgroup. Its values away from that subgroup play no role. -/
structure CommonCoefficient (U : OpenSubgroup B) (s : Set (UnitaryClass.{0,0} H)) where
  value : H → ℂ
  continuous : Continuous value
  one : value 1 = 1
  realizes : ∀ π ∈ s, ∃ p : π.model.P.space, ∀ g : H, g.val ∈ U →
    inner ℂ p (π.model.act g p) = value g

namespace CommonCoefficient

variable {U : OpenSubgroup (AdelicGroupPoints F G)}
  {s : Set (UnitaryClass.{0,0} (normOneSubgroup F G))}
  (C : CommonCoefficient U s) (m : Measure (normOneSubgroup F G)) [m.IsHaarMeasure]

private theorem average (D : TestCompacts F G) [CompactSpace D.K] [MeasurableSpace D.K]
    [BorelSpace D.K] [SecondCountableTopology D.K] (ν : Measure D.K)
    [IsFiniteMeasure ν] [ν.IsOpenPosMeasure] [LocallyOfFiniteType G.X.hom]
    {ψ : B → ℂ} (hψ : IsAdelicTestFunction F G ψ)
    (hs : ∀ x, x ∉ U → ψ x = 0) (hp : (∫ g : H, ψ g.val * C.value g ∂m) ≠ 0)
    (T R : D.K → B → B) (hT : Continuous (Function.uncurry T))
    (hR : Continuous (Function.uncurry R)) (hi : ∀ k x, R k (T k x) = x)
    (h1 : ∀ x, T 1 x = x) (hU : ∀ k x, x ∈ U → R k x ∈ U) :
    ∃ w ∈ CompactRepresentativeWeights.finiteWeights (K := D.K),
      (∀ x, x ∉ U → (∫ k, w k * ψ (T k x) ∂ν) = 0) ∧
      (∫ g : H, (∫ k, w k * ψ (T k g.val) ∂ν) * C.value g ∂m) ≠ 0 := by
  let q : C(D.K, ℂ) := ⟨_, continuous_integral_normOne m C.continuous
    hψ.1.1 hψ.2.1 hT hR hi⟩
  have hq : q 1 ≠ 0 := by simpa only [q, ContinuousMap.coe_mk, h1] using hp
  obtain ⟨w, hw, hn⟩ := exists_mem_finiteWeights_integral_ne_zero ν
    (dense_finiteWeights_infinite F G D.K) q hq
  refine ⟨w, hw, fun x hx => ?_, ?_⟩
  · have hz (k : D.K) : ψ (T k x) = 0 :=
      hs _ (fun h => hx (hi k x ▸ hU k _ h))
    simp [hz]
  · rw [integral_average_normOne m C.continuous ν w.continuous hψ.1.1 hψ.2.1 hT hR hi]
    exact hn

variable [LocallyOfFiniteType G.X.hom] {d : ℕ} (hd : SmoothOfRelativeDimension d G.X.hom)

include hd in
private theorem bump :
    ∃ ψ : B → ℂ, IsAdelicTestFunction F G ψ ∧ (∀ x, x ∉ U → ψ x = 0) ∧
      (∫ g : H, ψ g.val * C.value g ∂m) ≠ 0 := by
  have ho : IsOpen {g : H | 0 < (C.value g).re} :=
    isOpen_lt continuous_const (Complex.continuous_re.comp C.continuous)
  obtain ⟨V, hV, he⟩ := isOpen_induced_iff.mp ho
  have h1 : (1 : B) ∈ V := by
    change (1 : H) ∈ Subtype.val ⁻¹' V
    rw [he, mem_ofPred_eq, C.one]
    simp
  obtain ⟨φ, hφ, hs, hnn, hp⟩ := exists_adelicBump hd
    ((hV.inter U.isOpen).mem_nhds ⟨h1,U.one_mem⟩)
  refine ⟨fun x => φ x, hφ, fun x hx => ?_, ?_⟩
  · have hz : φ x = 0 := Classical.byContradiction fun h => hx (hs (subset_tsupport _ h)).2
    simp [hz]
  · let f (g : H) := (φ g.val : ℂ) * C.value g
    have hc : Continuous f := (hφ.1.1.comp continuous_subtype_val).mul C.continuous
    have hcs : HasCompactSupport f := (hφ.2.1.comp_isClosedEmbedding
      (isClosed_normOneSubgroup F G).isClosedEmbedding_subtypeVal).mul_right
    have hr : 0 < ∫ g, (f g).re ∂m := by
      refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 1)
        (Complex.continuous_re.comp hc) (hcs.comp_left Complex.zero_re) (fun g => ?_) ?_
      · dsimp only [f]
        rw [Complex.re_ofReal_mul]
        by_cases hz : φ g.val = 0
        · simp [hz]
        have hg : g ∈ Subtype.val ⁻¹' V := (hs (subset_tsupport _ hz)).1
        rw [he] at hg
        exact mul_nonneg (hnn _) (le_of_lt hg)
      · simpa [f, C.one] using hp.ne'
    intro hz
    have hm := Complex.reCLM.integral_comp_comm
      (hc.integrable_of_hasCompactSupport hcs : Integrable _ m)
    simp only [Complex.reCLM_apply] at hm
    rw [hm, show (∫ g, f g ∂m) = 0 from hz, Complex.zero_re] at hr
    exact lt_irrefl _ hr

variable (D : TestCompacts F G) (hK : ∀ k : D.K, ofInfinite F G k.val ∈ U)

include hd hK in
theorem test :
    ∃ f ∈ D.normOne, (∀ g : H, g.val ∉ U → f g = 0) ∧
      (∫ g, f g * C.value g ∂m) ≠ 0 := by
  have : CompactSpace D.K := isCompact_iff_compactSpace.mp D.compact
  let : MeasurableSpace D.K := borel D.K
  have : BorelSpace D.K := ⟨rfl⟩
  have : SecondCountableTopology D.K :=
    TopologicalSpace.Subtype.secondCountableTopology (D.K : Set (InfiniteAdelicGroupPoints F G))
  let ν : Measure D.K := Measure.haar
  let j (k : D.K) := ofInfinite F G k.val
  have hj : Continuous j := (map_continuous (ofInfinite F G)).comp continuous_subtype_val
  have h1 : j 1 = 1 := map_one (ofInfinite F G)
  obtain ⟨ψ, hψ, hs, hp⟩ := C.bump m hd
  obtain ⟨b, hb, hs', hp'⟩ := C.average m D ν hψ hs hp
    (fun k x => x * j k) (fun k x => x * (j k)⁻¹)
    (continuous_snd.mul (hj.comp continuous_fst))
    (continuous_snd.mul (hj.comp continuous_fst).inv)
    (by simp) (by simp [h1]) (fun k _ hx => U.mul_mem hx (U.inv_mem (hK k)))
  let r := rightCompactKernelAverage ν b ψ
  have hr : IsAdelicTestFunction F G r := isAdelicTestFunction_rightCompactKernelAverage ν hd b hψ
  obtain ⟨a, ha, hs'', hp''⟩ := C.average m D ν hr hs' hp'
    (fun k x => (j k)⁻¹ * x) (fun k x => j k * x)
    ((hj.comp continuous_fst).inv.mul continuous_snd)
    ((hj.comp continuous_fst).mul continuous_snd)
    (by simp) (by simp [h1]) (fun k _ hx => U.mul_mem (hK k) hx)
  have hrR : IsInfiniteSubgroupFiniteFunction F G D.K r :=
    isInfiniteSubgroupFiniteFunction_rightCompactKernelAverage ν b ⟨ψ, hψ.1.1⟩
      (finiteDimensional_span_leftTranslates hb)
  let f : D.ordinary.space := ⟨leftCompactKernelAverage ν a r,
    mem_ordinary_space D (isAdelicTestFunction_leftCompactKernelAverage ν hd a hr)
      (isInfiniteSubgroupFiniteFunction_leftCompactKernelAverage ν a ⟨r, hr.1.1⟩ hrR)
      (isInfiniteSubgroupFiniteFunction_leftCompactKernelAverage_inv ν a ⟨r, hr.1.1⟩
        (finiteDimensional_span_leftTranslates ha))⟩
  exact ⟨D.restrict f, LinearMap.mem_range_self _ _, fun g => hs'' g.val, hp''⟩

include hd hK C in
theorem detected :
    ∃ f ∈ D.normOne, ∀ π ∈ s, π.model.integrated m f ≠ 0 := by
  obtain ⟨f, hf, hs, hp⟩ := C.test m hd D hK
  refine ⟨f, hf, fun π hπ => ?_⟩
  obtain ⟨p, he⟩ := C.realizes π hπ
  have hc : Continuous fun g : H => π.model.act g p :=
    continuous_induced_rng.2 (π.model.continuous p)
  have hi : Integrable (fun g => f g • π.model.act g p) m :=
    (f.continuous.smul hc).integrable_of_hasCompactSupport f.hasCompactSupport.smul_right
  have hm : inner ℂ p (π.model.integrated m f p) = ∫ g, f g * C.value g ∂m := by
    rw [UnitaryModel.integrated_apply, ← integral_inner hi]
    apply integral_congr_ae
    filter_upwards with g
    by_cases hg : g.val ∈ U
    · rw [inner_smul_right, he g hg]
    · simp [hs g hg]
  intro hz
  exact hp (by rw [← hm, hz, zero_apply, inner_zero_right])

open private square_trace_ne_zero from Langlands.Stabilization.Ordinary.Spectral.UnitaryIndependence
attribute [local instance] DiscreteComponent.haar

include hd C in
theorem finite [IsAffineHom G.X.hom] (A : DiscreteComponent F G) (t : ℝ)
    (hU : ∀ k : A.A.D.K, ofInfinite F G k.val ∈ U)
    (hs : s ⊆ A.support t) (hf : A.FiniteProfiles t) : s.Finite := by
  obtain ⟨f, h, hn⟩ := C.detected A.dg hd A.A.D hU
  let g : A.A.D.normOne :=
    ⟨translatedSquare A.dg f 1, normOneSquare F G d hd A.A.D A.dg f h 1⟩
  have ht := A.data.family.finite_visible A.dg g.val (A.data.atRadius t)
    (fun i => (A.data.family.term i).finite_translateSpace _ _ _ (hf i) g)
  refine ht.subset (fun π hπ => ⟨(hs hπ).1, ?_⟩)
  have hc := A.traceable t g (A.estimated_of_finiteProfiles t hf g) ⟨π, hs hπ⟩
  have he : π.model.integrated A.dg g.val =
      (π.model.integrated A.dg f).adjoint ∘L π.model.integrated A.dg f := by
    change π.model.integrated A.dg (translatedSquare A.dg f 1) = _
    rw [integrated_translatedSquare]
    simp [ContinuousLinearMap.one_def]
  change IsTraceClass (π.model.integrated A.dg g.val) at hc
  change operatorTrace (π.model.integrated A.dg g.val) ≠ 0
  rw [he] at hc ⊢
  exact square_trace_ne_zero _ (hn π hπ) hc

end CommonCoefficient
end Langlands.Stabilization.Ordinary.Spectral

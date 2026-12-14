import Langlands.Global.HermitianNormalizedFibers
import Langlands.Global.HermitianMiddleTest
/-! # Absolute continuity of the finite middle projection -/

/-! # Normalized Hermitian frame fibers over a division algebra -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096

open MeasureTheory MeasureTheory.Measure Module Langlands.Shimura NumberField Filter Topology Set
open scoped TensorProduct Classical

namespace Langlands.Global.WeilSiegel

open RankinSelbergGlobal RankinSelbergGlobal.EqualAnalytic
open Langlands.Automorphic.CuspidalWhittaker
variable {r d : ℕ}
variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B] (σ : AlgebraInvolution ℚ B)
    (a : rationalLevels σ) (c : Basis (Fin r) ℚ (rationalLevels σ))
    (b : Basis (Fin d) ℚ (B × B × B))
local notation "A" => ℝ ⊗[ℚ] B
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => Af ⊗[ℚ] B
local notation "Z" => ((A × A × A) × (Bf × Bf × Bf))
local notation "μ₀" => frameHaar b
local notation "Q" => adelicFramePhase σ a
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : MeasurableSpace A := borel A
private local instance : BorelSpace A := ⟨rfl⟩
private local instance : TopologicalSpace Bf := moduleTopology Af Bf
private local instance : IsModuleTopology Af Bf := ⟨rfl⟩
private local instance : IsTopologicalRing Bf := IsModuleTopology.isTopologicalRing Af Bf
private local instance : MeasurableSpace Bf := borel _
private local instance : BorelSpace Bf := ⟨rfl⟩
private local instance : T2Space Af := Shimura.t2Space_finiteAdeles ℚ
private local instance : LocallyCompactSpace Af := finiteAdeles_locallyCompactSpace ℚ
private local instance : SecondCountableTopology Af := finiteAdeles_secondCountableTopology ℚ

private def finiteCoordinates : Bf ≃ₜ (Fin (finrank ℚ B) → Af) :=
  let e := ((Module.finBasis ℚ B).baseChange Af).equivFun
  ⟨e.toEquiv, IsModuleTopology.continuous_of_linearMap e.toLinearMap,
    IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap⟩

private local instance : T2Space Bf := (finiteCoordinates (B := B)).symm.t2Space
private local instance : LocallyCompactSpace Bf :=
  (finiteCoordinates (B := B)).isClosedEmbedding.locallyCompactSpace
private local instance : SecondCountableTopology Bf :=
  (finiteCoordinates (B := B)).secondCountableTopology

local notation "Xf" => (Bf × Bf × Bf)
private local instance : MeasurableSpace Aˣ := borel _
private local instance : BorelSpace Aˣ := ⟨rfl⟩
private local instance : SecondCountableTopology Aˣ := Units.isEmbedding_embedProduct.secondCountableTopology
private local instance : LocallyCompactSpace Aˣ := by
  let : CompleteSpace A := FiniteDimensional.complete ℝ A
  exact Units.isOpenEmbedding_val.locallyCompactSpace

local notation "P" => (A × σ.realSkew × Aˣ)
local notation "X" => (A × A × A)
open scoped Pointwise ENNReal
open RationalLattice

private theorem compact_sup_open (U V : AddSubgroup Bf) (hc : IsCompact (U : Set Bf))
    (ho : IsOpen (U : Set Bf)) (hv : IsCompact (V : Set Bf)) :
    IsCompact ((U ⊔ V : AddSubgroup Bf) : Set Bf) ∧ IsOpen ((U ⊔ V : AddSubgroup Bf) : Set Bf) := by
  constructor
  · have he : ((U ⊔ V : AddSubgroup Bf) : Set Bf) = (U : Set Bf) + (V : Set Bf) := by
      ext x
      exact AddSubgroup.mem_sup
    rw [he]
    exact hc.add hv
  · exact (U ⊔ V).isOpen_of_mem_nhds (g := 0) (mem_of_superset (ho.mem_nhds U.zero_mem)
      (show U ≤ U ⊔ V from le_sup_left))

/-- Every compact set in the finite algebra lies in one compact open subgroup. -/
theorem exists_compact_open_frame_subgroup {K : Set Bf} (hk : IsCompact K) :
    ∃ U : AddSubgroup Bf, IsCompact (U : Set Bf) ∧ IsOpen (U : Set Bf) ∧ K ⊆ U := by
  let e := finBasis ℚ B
  let L := Submodule.span ℤ (range e)
  let : Submodule.IsLattice ℚ L := ⟨Submodule.fg_span (finite_range e),
    eq_top_iff.mpr (e.span_eq.ge.trans (Submodule.span_mono Submodule.subset_span))⟩
  let H := completedIntegralLattice L
  obtain ⟨hc,ho⟩ := isCompact_isOpen_completedIntegralLattice L
  let I := {U : AddSubgroup Bf // IsCompact (U : Set Bf) ∧ IsOpen (U : Set Bf)}
  let : Nonempty I := ⟨⟨H,hc,ho⟩⟩
  let S := fun u : I => (u.val : Set Bf)
  have hd : Directed (· ⊆ ·) S := by
    intro u v
    exact ⟨⟨u.val ⊔ v.val,compact_sup_open _ _ u.property.1 u.property.2 v.property.1⟩,
      show u.val ≤ u.val ⊔ v.val from le_sup_left, show v.val ≤ u.val ⊔ v.val from le_sup_right⟩
  have hcov : K ⊆ ⋃ u, S u := by
    intro x _
    let l := (LinearMap.id (R := Af) (M := Af)).smulRight x
    let V := (integralFiniteAdeles ℚ).toAddSubgroup.map l.toAddMonoidHom
    have hv : IsCompact (V : Set Bf) := (isCompact_integralFiniteAdeles ℚ).image
      (IsModuleTopology.continuous_of_linearMap l)
    have hx : x ∈ V := ⟨1, (integralFiniteAdeles ℚ).one_mem, one_smul Af x⟩
    exact mem_iUnion.mpr ⟨⟨H ⊔ V,compact_sup_open _ _ hc ho hv⟩,
      (show V ≤ H ⊔ V from le_sup_right) hx⟩
  obtain ⟨u,hu⟩ := hk.elim_directed_cover S (fun u => u.property.2) hcov hd
  exact ⟨u.val,u.property.1,u.property.2,hu⟩

/-- Projection of a finite frame onto the first coordinate in its hyperbolic plane. -/
def finiteFrameMiddle (z : Xf) : Bf := z.2.1

private theorem middle_of_box_null (ν : Measure Xf) [IsFiniteMeasureOnCompacts ν]
    (μ : Measure Bf) (h : ∀ U : AddSubgroup Bf, IsCompact (U : Set Bf) → IsOpen (U : Set Bf) →
      ∀ K : Set Bf, IsCompact K → K ⊆ U → μ K = 0 → ν ((U : Set Bf) ×ˢ K ×ˢ (U : Set Bf)) = 0) :
    ν.map finiteFrameMiddle ≪ μ := by
  apply AbsolutelyContinuous.mk
  intro S hs hS
  have hm : Continuous (finiteFrameMiddle (B := B)) := continuous_snd.fst
  rw [Measure.map_apply hm.measurable hs]
  by_contra hn
  have : SigmaFinite ν := by infer_instance
  have : TopologicalSpace.PseudoMetrizableSpace Xf := by infer_instance
  have : SigmaCompactSpace Xf := by infer_instance
  obtain ⟨C,hC,hc,hp⟩ := (hm.measurable hs).exists_lt_isCompact (pos_of_ne_zero hn)
  obtain ⟨U,hu,ho,hsu⟩ := exists_compact_open_frame_subgroup
    ((hc.image continuous_fst).union ((hc.image hm).union (hc.image continuous_snd.snd)))
  have hz := h U hu ho _ (hc.image hm) (fun _ hx => hsu (.inr (.inl hx)))
    (measure_mono_null (image_subset_iff.mpr hC) hS)
  refine hp.ne' (measure_mono_null ?_ hz)
  intro x hx
  exact ⟨hsu (.inl (mem_image_of_mem _ hx)), mem_image_of_mem _ hx,
    hsu (.inr (.inr (mem_image_of_mem _ hx)))⟩

private theorem haar_null_middle (μ : Measure Bf) [μ.IsAddHaarMeasure] {K : Set Bf}
    (hK : μ K = 0) : ∀ᵐ z ∂μ₀, z.2.2.1 ∉ K := by
  let dx : Measure X := addHaar
  let : dx.IsAddHaarMeasure := inferInstanceAs (addHaar (G := X)).IsAddHaarMeasure
  let ρ := dx.prod (μ.prod (μ.prod μ))
  let : (μ.prod μ).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let : (μ.prod (μ.prod μ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let : ρ.IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  rw [isAddLeftInvariant_eq_smul μ₀ ρ]
  apply ae_smul_measure
  exact Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae
    (Measure.quasiMeasurePreserving_fst.ae (measure_eq_zero_iff_ae_notMem.mp hK)))

variable [IsSimpleRing B]
variable {dx : Measure (ℝ ⊗[ℚ] B)} {dw : Measure σ.realSkew} {dy : Measure (ℝ ⊗[ℚ] B)ˣ}
    {ν : rationalLevels σ → Measure ((Af ⊗[ℚ] B) × (Af ⊗[ℚ] B) × (Af ⊗[ℚ] B))}
    [dx.IsAddHaarMeasure] [dw.IsAddHaarMeasure] [dy.IsHaarMeasure]

omit [IsSimpleRing B] in
private theorem finite_null_of_test (i : rationalLevels σ) [SFinite (ν i)]
    (S : Set Xf) (hs : MeasurableSet S)
    (h : ∀ φ : SchwartzMap X ℂ, HasCompactSupport φ →
      let f := compactOpenFrameTest S φ
      Integrable f (adelicFrameMeasure σ a dx dw dy ν (fun _ => 1)) ∧
      (∫ z, f z ∂adelicFrameMeasure σ a dx dw dy ν (fun _ => 1)) = 0) : ν i S = 0 := by
  let y : P := (0,0,1)
  obtain ⟨g,-,hg,hg',hn,hg1⟩ := exists_contDiff_tsupport_subset (E := X) (s := Set.univ)
    (x := frameChart σ a i y) (n := ⊤) Filter.univ_mem
  have hg'' : HasCompactSupport (Complex.ofRealCLM ∘ g) := hg.comp_left rfl
  let φ : SchwartzMap X ℂ := hg''.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg')
  let f := compactOpenFrameTest S φ
  let ξ := adelicFrameMeasure σ a dx dw dy ν (fun _ => 1)
  obtain ⟨hi,he⟩ := h φ hg''
  have hnn : 0 ≤ fun z => (f z).re := by
    intro z
    change 0 ≤ (f z).re
    by_cases hz : z.2 ∈ S
    · unfold f
      rw [compactOpenFrameTest, indicator_of_mem (show z ∈ Prod.snd ⁻¹' S from hz)]
      exact (hn (Set.mem_range_self z.1)).1
    · simp [f,compactOpenFrameTest,hz]
  have he' : (fun z => (f z).re) =ᵐ[ξ] 0 := (integral_eq_zero_iff_of_nonneg hnn hi.re).mp (by
    exact (integral_re hi).trans (congrArg Complex.re he))
  let O := {x | 0 < g x}
  have ho : IsOpen O := isOpen_lt continuous_const hg'.continuous
  have hpos : frameMeasure σ a dx dw dy i O ≠ 0 := by
    rw [frameMeasure,Measure.map_apply (continuous_frameChart σ a i).measurable ho.measurableSet]
    exact ((ho.preimage (continuous_frameChart σ a i)).measure_pos _
      ⟨y, show 0 < g (frameChart σ a i y) by rw [hg1]; norm_num⟩).ne'
  have hz : ξ (O ×ˢ S) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [he'] with z hz
    intro hm
    change (f z).re = 0 at hz
    unfold f at hz
    rw [compactOpenFrameTest,indicator_of_mem (show z ∈ Prod.snd ⁻¹' S from hm.2)] at hz
    exact (show 0 < g z.1 from hm.1).ne' hz
  simp only [ξ,adelicFrameMeasure,ENNReal.ofReal_one,one_smul,Measure.sum_apply _
    (ho.measurableSet.prod hs),ENNReal.tsum_eq_zero] at hz
  specialize hz i
  rw [Measure.prod_prod] at hz
  exact (mul_eq_zero.mp hz).resolve_left hpos

set_option maxHeartbeats 850000 in
/-- At each rational level, the middle-coordinate image of the normalized
finite measure is absolutely continuous with respect to additive Haar measure. -/
theorem IsNormalizedFrameFamily.absolutelyContinuous_middle
    (h : IsNormalizedFrameFamily σ a c b dx dw dy ν) (ha : IsUnit (a : B))
    (hσ : σ.IsSecondKind) (hdiv : ∀ u : B, u ≠ 0 → IsUnit u)
    (i : rationalLevels σ) (μ : Measure Bf) [μ.IsAddHaarMeasure] :
    (ν i).map finiteFrameMiddle ≪ μ := by
  have : IsFiniteMeasureOnCompacts (ν i) := h.finite_on_compacts σ a c b i
  have hu : ∀ t : rationalLevels σ, t ≠ 0 → IsUnit (t : B) := fun t ht =>
    hdiv _ (fun h => ht (Subtype.ext h))
  have hl := h.kernelLimit σ a c b ha hσ hdiv (m := 1) zero_le_one
  have hp := hasCompactOpenPhaseSums b σ a ha hσ hdiv
  apply middle_of_box_null
  intro U hc ho K hk hs hK
  refine finite_null_of_test σ a (dx := dx) (dw := dw) (dy := dy) (ν := ν) i _
    (hc.measurableSet.prod (hk.measurableSet.prod hc.measurableSet)) ?_
  intro φ hφ
  obtain ⟨hi,he⟩ := hl.integral_middle σ a c b hu hp U hc ho hk hs φ hφ
  refine ⟨hi,he.trans ?_⟩
  have hz : middleFrameTest U K φ =ᵐ[μ₀] 0 := by
    filter_upwards [haar_null_middle b μ hK] with z hz
    simp [middleFrameTest,compactOpenFrameTest,hz]
  have ht (t : symmetricFrequency σ) : framePhaseIntegral b σ a (middleFrameTest U K φ) t = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hz] with z hz using by simp [hz]
  change _ * ((∫ z, middleFrameTest U K φ z ∂μ₀) +
    ∑' t, framePhaseIntegral b σ a (middleFrameTest U K φ) t) = 0
  simp [integral_eq_zero_of_ae hz,ht]

end Langlands.Global.WeilSiegel

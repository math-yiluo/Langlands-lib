import Langlands.Representation.RealReductive.CartanDescentHaar
import Langlands.Representation.RealReductive.ConjugationAverageSchwartz
import Langlands.Analysis.FixedSupportTestFamily
import Langlands.Analysis.DistributionFamilyIntegral
import Langlands.Analysis.LocalSmoothCutoff

/-! # Smoothness of the weighted conjugation integral -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Topology Filter Set Langlands.Analysis
open scoped ContDiff Manifold Pointwise

namespace Langlands.RealReductive.RealReductiveGroup

open private zeroToUnits zeroExpStructure zeroRangeEquiv contMDiff_comp_zeroRangeEquiv_symm
  from Langlands.Representation.RealReductive.Schwartz

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {h : LieSubalgebra ℝ R.lieAlgebra} {s : R.zeroGroup}

variable (μ : Measure R.zeroGroup) [IsFiniteMeasureOnCompacts μ]

set_option maxHeartbeats 600000 in
theorem contDiff_descent_integral (s : R.zeroGroup) {w f : R.zeroGroup → ℂ}
    (hw : Continuous w) (hws : HasCompactSupport w) (hf : R.IsSmoothOnZeroGroup f) :
    ContDiff ℝ ∞ (fun X => ∫ x, w x * f (x⁻¹ * (s * R.zeroGroupExp X) * x) ∂μ) := by
  let : T2Space R.zeroGroup := R.isClosedEmbedding_zeroGroupToUnits.isEmbedding.t2Space
  let : SecondCountableTopology R.zeroGroup :=
    (Units.isOpenEmbedding_val.isEmbedding.comp R.isClosedEmbedding_zeroGroupToUnits.isEmbedding).secondCountableTopology
  let hG := zeroExpStructure R
  let e := zeroRangeEquiv R
  let E := R.zeroGroupLieAlgebra
  let J := (zeroToUnits R).range
  let := hG.chartedSpace
  let := hG.lieGroup ∞
  let Φ (x : J) (z : ℂ) (X : E) := z * (f ∘ e.symm) (x⁻¹ * (e s * hG.expG X) * x)
  have hf' := contMDiff_comp_zeroRangeEquiv_symm R hf
  have hΦ {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
      {x : V → J} {z : V → ℂ} {X : V → E}
      (hx : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ x) (hz : ContDiff ℝ ∞ z) (hX : ContDiff ℝ ∞ X) :
      ContDiff ℝ ∞ (fun t => Φ (x t) (z t) (X t)) := by
    exact hz.mul (hf'.comp ((hx.inv.mul (contMDiff_const.mul
      (hG.contMDiff_expG.comp hX.contMDiff))).mul hx)).contDiff
  let Ψ (x : R.zeroGroup) := Φ (e x) (w x)
  have hΨ : SmoothCompactFamily Ψ := by
    refine ⟨fun x => hΦ (x := fun _ => e x) (z := fun _ => w x) (X := id)
      contMDiff_const contDiff_const contDiff_id, ?_, ⟨tsupport w,hws,?_⟩⟩
    · intro i
      apply continuous_iff_continuousAt.mpr
      intro q
      let a := e q.1
      let C := hG.chart a
      have ha : a ∈ C.source := hG.chartedSpace.mem_chart_source a
      let D := (E × ℂ) × E
      let F := fun t : D => Φ (a * hG.expG t.1.1) t.1.2 t.2
      have hF : ContDiff ℝ ∞ F := hΦ (x := fun t : D => a * hG.expG t.1.1)
        (z := fun t : D => t.1.2) (X := fun t : D => t.2)
        (contMDiff_const.mul (hG.contMDiff_expG.comp contDiff_fst.fst.contMDiff))
        contDiff_fst.snd contDiff_snd
      have he : ContinuousAt (fun p : R.zeroGroup × E => e p.1) q :=
        (e.continuous.comp continuous_fst).continuousAt
      have hc : ContinuousAt (fun p : R.zeroGroup × E => C (e p.1)) q :=
        ContinuousAt.comp_of_eq (C.continuousAt ha) he rfl
      have hp : ContinuousAt (fun p : R.zeroGroup × E => ((C (e p.1), w p.1),p.2)) q :=
        (hc.prodMk (hw.comp continuous_fst).continuousAt).prodMk continuous_snd.continuousAt
      refine ((continuous_iteratedFDeriv_snd hF i).continuousAt.comp hp).congr_of_eventuallyEq ?_
      filter_upwards [he.eventually (C.open_source.mem_nhds ha)] with p h
      have hx : a * hG.expG (C (e p.1)) = e p.1 := C.left_inv h
      simp only [Function.comp_apply,F,hx,Ψ]
    · intro x hx X
      simp [Ψ,Φ,image_eq_zero_of_notMem_tsupport hx]
  convert contDiff_integral_family (μ := μ) hΨ using 1
  funext X
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  have he : e (R.zeroGroupExp X) = hG.expG X := R.zeroRangeEquiv_zeroGroupExp _
  simp only [Ψ,Φ,Function.comp_apply,← he,← map_inv,← map_mul,e.symm_apply_apply]


theorem descentVal_zeroGroupExp (X : R.zeroGroupLieAlgebra) :
    R.descentVal (R.zeroGroupExp X) = NormedSpace.exp (X : A) :=
  congrArg (fun x : (zeroToUnits R).range => ((x : Aˣ) : A)) (R.zeroRangeEquiv_zeroGroupExp X)

theorem descentConj_zeroAd (l : R.zeroGroup) (X : R.zeroGroupLieAlgebra) :
    R.descentConj l X = (R.zeroAd l⁻¹ X : A) := by
  rw [R.coe_zeroAd,Subgroup.coe_inv,map_inv,inv_inv]
  change R.descentConj l X = ((R.zeroGroupToUnits l)⁻¹ : Aˣ).val * (X : A) * (R.zeroGroupToUnits l : A)
  unfold descentConj
  change ((R.zeroGroupToUnits l)⁻¹ : Aˣ).val * (X : A) * (↑((R.zeroGroupToUnits l)⁻¹)⁻¹ : A) = _
  rw [inv_inv]

/-- A common smooth compact test on the ambient algebra for a fixed weight. -/
theorem exists_descent_test (s : R.zeroGroup) {w f : R.zeroGroup → ℂ}
    (hw : Continuous w) (hws : HasCompactSupport w) (hf : R.IsSmoothOnZeroGroup f)
    (hfs : HasCompactSupport f) :
    ∃ F : A → ℂ, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
      ∀ᶠ X : R.zeroGroupLieAlgebra in 𝓝 0, ∀ l : R.cartanDescentGroup s,
        F (R.zeroAd (l : R.zeroGroup)⁻¹ X : A) =
          ∫ x, w x * f (((l : R.zeroGroup) * x)⁻¹ * (s * R.zeroGroupExp X) * ((l : R.zeroGroup) * x)) ∂μ := by
  obtain ⟨D,hD,hn⟩ := R.compact_descent_log s (hws.mul (hfs.mul hws.inv))
  obtain ⟨r,_,hr⟩ := hD.isBounded.subset_ball_lt 0 (0 : A)
  obtain ⟨V,hV⟩ := R.zeroGroupLieAlgebra.exists_isCompl
  let p := Submodule.projectionOnto R.zeroGroupLieAlgebra V hV
  let g (X : R.zeroGroupLieAlgebra) := ∫ x, w x * f (x⁻¹ * (s * R.zeroGroupExp X) * x) ∂μ
  have hg : ContDiff ℝ ∞ (g ∘ p) := (R.contDiff_descent_integral μ s hw hws hf).comp
    p.toContinuousLinearMap.contDiff
  obtain ⟨b,_,hb,hbs,hb'⟩ := exists_contDiff_cutoff_smul Metric.isOpen_ball hD hr hg.contDiffOn
  refine ⟨fun X => b X • g (p X), hb', ?_, ?_⟩
  · have hs : HasCompactSupport b := (isCompact_closedBall (0 : A) r).of_isClosed_subset
      (isClosed_tsupport b) (hbs.trans Metric.ball_subset_closedBall)
    exact hs.smul_right
  have ht : Tendsto (fun X : R.zeroGroupLieAlgebra => (X : A)) (𝓝 0) (𝓝 0) :=
    continuous_subtype_val.tendsto _
  filter_upwards [ht.eventually hn] with X hX
  intro l
  let Z := R.zeroAd (l : R.zeroGroup)⁻¹ X
  have hp : p (Z : A) = Z := Submodule.projectionOnto_apply_left hV Z
  have he : s * R.zeroGroupExp Z = (l : R.zeroGroup)⁻¹ * (s * R.zeroGroupExp X) * l := by
    rw [show Z = R.zeroAd (l : R.zeroGroup)⁻¹ X from rfl, R.zeroGroupExp_zeroAd, inv_inv,
      ← mul_assoc (l : R.zeroGroup)⁻¹ s, (R.descent_commute l.property).inv_right.eq.symm]
    simp only [mul_assoc]
  change b (Z : A) • g (p (Z : A)) = _
  rw [hp]
  have he' : g Z = ∫ x, w x * f (((l : R.zeroGroup) * x)⁻¹ *
      (s * R.zeroGroupExp X) * ((l : R.zeroGroup) * x)) ∂μ := by
    unfold g
    simp only [he, mul_inv_rev, mul_assoc]
  rw [he']
  by_cases hz : (Z : A) ∈ D
  · rw [show b (Z : A) = 1 from hb hz, one_smul]
  · have hzero (x : R.zeroGroup) : w x * f (((l : R.zeroGroup) * x)⁻¹ *
        (s * R.zeroGroupExp X) * ((l : R.zeroGroup) * x)) = 0 := by
      by_contra hne
      obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp hne
      apply hz
      change (R.zeroAd (l : R.zeroGroup)⁻¹ X : A) ∈ D
      rw [← R.descentConj_zeroAd]
      apply hX l _ (R.descentVal_zeroGroupExp X)
      have hx' := subset_tsupport w hx
      exact ⟨x,hx',_,⟨_,subset_tsupport f hy,x⁻¹,by simpa,rfl⟩,by group⟩
    simp only [hzero,integral_zero,smul_zero]

end Langlands.RealReductive.RealReductiveGroup

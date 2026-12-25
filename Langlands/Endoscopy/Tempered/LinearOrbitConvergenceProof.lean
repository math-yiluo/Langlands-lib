import Langlands.Endoscopy.Tempered.LinearOrbitConvergenceStatement
import Langlands.Endoscopy.Tempered.OrbitConvergenceProof
import Langlands.Endoscopy.Tempered.ExponentialModulusProof

/-! # Restricting the image of additive Haar measure to an orbit -/

noncomputable section
open scoped Topology ENNReal
namespace Langlands.Endoscopy.Tempered
open MeasureTheory MeasureTheory.Measure MulAction QuotientIntegration HarmonicAnalysis

universe g y f v

/-- An automorphism acting as the identity on the quotient has the same
determinant as its action on the subspace. -/
theorem det_eq_of_sub_mem {F W : Type*} [Field F] [AddCommGroup W] [Module F W]
    [FiniteDimensional F W] (V : Submodule F W) (T : W ≃ₗ[F] W) (U : V ≃ₗ[F] V)
    (hu : ∀ v : V, (U v : W) = T v) (ht : ∀ w, T w - w ∈ V) :
    LinearEquiv.det T = LinearEquiv.det U := by
  have h : V ≤ V.comap T.toLinearMap := fun w hw => by
    change T w ∈ V
    rw [← hu ⟨w,hw⟩]
    exact (U _).property
  have hq : V.mapQ V T.toLinearMap h = LinearMap.id := by
    apply LinearMap.ext
    intro q
    induction q using Submodule.Quotient.induction_on with
    | _ w => exact (Submodule.Quotient.eq V).mpr (ht w)
  have hr : T.toLinearMap.restrict h = U.toLinearMap :=
    LinearMap.ext fun v => Subtype.ext (hu v).symm
  apply Units.ext
  rw [LinearEquiv.coe_det, LinearEquiv.coe_det, LinearMap.det_eq_det_mul_det V _ h,
    hq, hr, LinearMap.det_id, mul_one]

private theorem orbit_borel {G X : Type*} [Group G] [TopologicalSpace G]
    [SigmaCompactSpace G] [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [MulAction G X] [ContinuousSMul G X] (x : X) : MeasurableSet (orbit G x) := by
  have hc : Continuous (fun g : G => g • x) := continuous_id.smul continuous_const
  obtain ⟨K,hK,h⟩ := isSigmaCompact_range hc
  change MeasurableSet (Set.range (fun g : G => g • x))
  rw [← h]
  exact MeasurableSet.iUnion fun n => (hK n).measurableSet

/-- Construct the relatively invariant measure by restricting the image of
Haar measure to the orbit. -/
theorem linearOrbitConvergence : LinearOrbitConvergenceStatement.{g,y,f,v} := by
  intro G _ _ _ _ _ _ _ _ X _ _ _ _ _ _ _ _ x P hP _ _ F _ _ _ _ V _ _ _ _ _ i hi h hp
  borelize V
  let _ : MeasurableSpace P := borel P
  have : BorelSpace P := ⟨rfl⟩
  let _ := IsModuleTopology.isTopologicalAddGroup F V
  let _ := t2Space_of_finiteDimensional F V
  let _ := locallyCompactSpace_of_finiteDimensional F V
  let μ : Measure V := addHaar
  let σ := (μ.map i).restrict (orbit G x)
  have ho : MeasurableSet (orbit G x) := orbit_borel x
  have hi' := hi.continuous.measurable
  have : IsFiniteMeasureOnCompacts σ := by
    constructor
    intro K hK
    refine lt_of_le_of_lt (Measure.restrict_le_self K) ?_
    rw [Measure.map_apply hi' hK.measurableSet]
    exact (hi.isCompact_preimage hK).measure_lt_top
  have hσ : σ ≠ 0 := by
    obtain ⟨v,hv⟩ := h
    suffices 0 < σ Set.univ by
      intro hz
      rw [hz, Measure.coe_zero, Pi.zero_apply] at this
      exact lt_irrefl _ this
    unfold σ
    rw [Measure.restrict_apply_univ, Measure.map_apply hi' ho]
    exact measure_pos_of_mem_nhds μ (show i ⁻¹' orbit G x ∈ 𝓝 v from hv)
  intro H _ _ _ _ _ dg _ _ dh _ _ ν hν
  refine orbitConvergence G x P hP σ hσ (ae_restrict_mem ho) ?_ dg dh ν hν
  intro p
  obtain ⟨T,hT,hdet⟩ := hp p
  let a (y : X) := p.val⁻¹ • y
  have ha : Measurable a := (continuous_const.smul continuous_id).measurable
  have hpre : a ⁻¹' orbit G x = orbit G x := by
    ext y
    constructor
    · intro hy
      have := mem_orbit_of_mem_orbit p.val (show a y ∈ orbit G x from hy)
      simpa [a] using this
    · exact fun hy => mem_orbit_of_mem_orbit p.val⁻¹ hy
  have hcomp : a ∘ i = i ∘ T.symm := by
    funext w
    change p.val⁻¹ • i w = i (T.symm w)
    rw [inv_smul_eq_iff, ← hT, T.apply_symm_apply]
  have hm : Measurable T.symm :=
    (IsModuleTopology.continuous_of_linearMap T.symm.toLinearMap).measurable
  have hmap : (μ.map i).map a = (modularCharacter p : ℝ≥0∞) • μ.map i := by
    rw [Measure.map_map ha hi', hcomp, ← Measure.map_map hi' hm, map_inverse_linear,
      Measure.map_smul _ hi'.aemeasurable, hdet]
    rfl
  have hres := Measure.restrict_map (μ := μ.map i) ha ho
  rw [hpre, hmap, Measure.restrict_smul] at hres
  exact hres.symm

end Langlands.Endoscopy.Tempered

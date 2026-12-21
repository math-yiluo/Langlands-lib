import Langlands.Covering.KazhdanPatterson.KPArchRegularSplitStatement
import Langlands.Covering.KazhdanPatterson.KPArchRegularSmoothProof
import Langlands.Covering.KazhdanPatterson.KPJointSplitPair
import Langlands.Representation.Archimedean.FiniteCoverExponential
import Langlands.BaseChange.CentralScalarTranslation
import Langlands.BaseChange.GeneralLinearConjugationInduction
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Global.ArchimedeanGL KPArchRadial JacquetLanglands
open BaseChange KTheory NumberField TraceFormula QuotientIntegration _root_.MeasureTheory
open GlobalClassFieldTheory.Reciprocity LocalClassField
open NormalizedTwoCocycle.Extension (inl)
open scoped Classical Real _root_.Topology
attribute [local instance] trivialCoefficientAction
open scoped NNReal

open private positiveUnitRoot from Langlands.Covering.KazhdanPatterson.KPSplitCentreQuotientGeometry
open private power_continuousAt from Langlands.Covering.KazhdanPatterson.KPArchRegularSmoothProof
open private corrected_family orbit_weights orbit_weight_ne_zero orbit_conj from
  Langlands.Covering.KazhdanPatterson.KPArchRegularLiftProof

private theorem splitScalar_is_scalar {K : Type} [Field K] [NumberField K]
    (v : NumberField.InfinitePlace K) (t : ℝ≥0ˣ) :
    ∃ a : (placeCompletion K (.inr v))ˣ, splitScalar v t = GeneralLinear.scalar a := by
  let b := PositiveRealIdeles.full K (positiveUnitRoot (Module.finrank ℚ K * 2) t)
  change ∃ a, Matrix.GeneralLinearGroup.map (kpAdeleEval (.inr v))
    (Matrix.GeneralLinearGroup.scalar (Fin 2) b) = GeneralLinear.scalar a
  rw [Matrix.GeneralLinearGroup.map_scalar]
  exact ⟨_, rfl⟩

/-- The corrected power and the translated lift agree by connectedness of
positive scalars. The Weyl ratio is unchanged, giving split orbital matching. -/
theorem kpArchRegularSplit : KPArchRegularSplitStatement := by
  intro K _ _ n _ hζ C
  let := C.topology
  have := C.group
  let := C.datum.adelicTopology
  have := C.datum.adelic_isTopologicalGroup C.levels
  intro Γ e p z hc hz
  let : ConnectedSpace {x : ℝ // 0 < x} :=
    isConnected_iff_connectedSpace.mp (isConnected_Ioi (a := (0 : ℝ)))
  let : ConnectedSpace ℝ≥0ˣ := (Nonneg.unitsHomeomorphPos ℝ).connectedSpace_iff.mpr inferInstance
  have hp := (isFiniteCentralCover_kpPureArchimedeanProjection C.datum C.levels C.proj).isCoveringMap
  have hs (t : ℝ≥0ˣ) (v : NumberField.InfinitePlace K) : e (p (z t)) v = splitScalar v t := hz t v
  have hpow (t : ℝ≥0ˣ) (g : InfiniteAdelicGL K 2) : (p (z t) * g) ^ n = p (z (t ^ n)) * g ^ n := by
    have hcomm : Commute (p (z t)) g := by
      apply e.injective
      rw [map_mul, map_mul]
      funext v
      rw [Pi.mul_apply, Pi.mul_apply, hs]
      exact (splitScalar_commute v t _).eq
    rw [hcomm.mul_pow, map_pow z, map_pow p]
  have hw (t : ℝ≥0ˣ) (g : InfiniteAdelicGL K 2) : kpArchRootWeyl (p (z t) * g) = kpArchRootWeyl g := by
    unfold kpArchRootWeyl
    rw [map_mul]
    apply Finset.prod_congr rfl
    intro v _
    obtain ⟨a, ha⟩ := splitScalar_is_scalar v t
    rw [Pi.mul_apply, show infiniteCoordinates K 2 (p (z t)) v = _ from hs t v, ha]
    exact congrArg (fun y : v.Completion => (√(‖y‖ ^ v.mult) : ℂ))
      (weylDiscriminant_scalar_mul a (e g v))
  have hd (g : InfiniteAdelicGL K 2) (hg : ∀ v, IsRegularSemisimple (e (g ^ n) v)) (t : ℝ≥0ˣ) :
      kpArchCorrectedPower C (p (z t) * g) = z (t ^ n) * kpArchCorrectedPower C g ∧
      ∀ b : Γ → ℂ, kpArchRegularPullback C b (p (z t) * g) =
        kpArchRegularPullback C (fun y => b (z (t ^ n) * y)) g := by
    let l (u : ℝ≥0ˣ) := kpArchCorrectedPower C (p (z u) * g)
    let r (u : ℝ≥0ˣ) := z (u ^ n) * kpArchCorrectedPower C g
    have hpg : Continuous (fun u => p (z u) * g) := (hp.continuous.comp hc).mul continuous_const
    have hl : Continuous l := by
      apply continuous_iff_continuousAt.mpr
      intro u
      refine (power_continuousAt C (p (z u) * g) ?_).comp (f := fun u => p (z u) * g) (x := u) hpg.continuousAt
      intro v
      obtain ⟨a, ha⟩ := splitScalar_is_scalar v (u ^ n)
      change IsRegularSemisimple (e ((p (z u) * g) ^ n) v)
      rw [hpow, map_mul, Pi.mul_apply, hs, ha]
      exact isRegularSemisimple_scalar_mul (hg v) a
    have hr : Continuous r := (hc.comp (continuous_id.pow n)).mul continuous_const
    have he : (p : Γ → InfiniteAdelicGL K 2) ∘ l = p ∘ r := by
      funext u
      simp only [l, r, Function.comp_apply, map_mul, p, kpArchCorrectedPower_projection]
      exact hpow u g
    have h1 : l 1 = r 1 := by simp [l, r]
    have ht : l t = r t := congrFun (hp.eq_of_comp_eq hl hr he 1 h1) t
    refine ⟨ht, fun b => ?_⟩
    dsimp only [l, r] at ht
    rw [kpArchRegularPullback, kpArchRegularPullback, hpow, hw, hw, ht]
  refine ⟨hd, ?_⟩
  intro x hx
  obtain ⟨a, ha, ha'⟩ := corrected_family C x hx
  refine ⟨a, ha, ?_⟩
  intro Q w _ α b q
  let g := e.symm fun v => linearOrbit x v (q v)
  have hg : ∀ v, IsRegularSemisimple (e (g ^ n) v) := by
    intro v
    dsimp only [g]
    rw [map_pow, ContinuousMulEquiv.apply_symm_apply, Pi.pow_apply, orbit_conj, ← map_pow,
      ← map_pow, MulAut.conj_apply, inv_inv, isRegularSemisimple_conj_iff]
    exact isRegularSemisimple_baseChange hx
  have hne : w x ≠ 0 := orbit_weight_ne_zero x (kpRegular_of_regular_pow hx)
  rw [kpJointSplitSource, ← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  have htrans : splitTranslate (kpArchRegularPullback C b ∘ e.symm) t
      (fun v => linearOrbit x v (q v)) = kpArchRegularPullback C b (p (z t) * g) := by
    rw [splitTranslate, Function.comp_apply]
    apply congrArg (kpArchRegularPullback C b)
    apply e.injective
    rw [ContinuousMulEquiv.apply_symm_apply, map_mul]
    funext v
    rw [Pi.mul_apply, hs, show e g = _ from e.apply_symm_apply _]
  rw [htrans, (hd g hg t).2, kpArchRegularPullback]
  dsimp only [g, e]
  rw [(orbit_weights (n := n) x q).1, (orbit_weights (n := n) x q).2, ha' q,
    ← mul_assoc, mul_div_cancel₀ _ hne]

end Langlands.KazhdanPatterson

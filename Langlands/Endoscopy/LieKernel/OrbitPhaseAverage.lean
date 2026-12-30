import Langlands.Endoscopy.LieKernel.OrbitPhaseShift
import Langlands.Endoscopy.LieKernel.DensityReductionProof
import Langlands.Endoscopy.LieKernel.RegularLocal
import Langlands.Endoscopy.LieKernel.OrbitalConvergence

/-! # Finite orbit averages of tests on the Lie algebra -/

noncomputable section

namespace Langlands.Endoscopy.LieKernel.OrbitPhase

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.Lie Weighted
open Weighted.RationalLie HarmonicAnalysis Filter _root_.Topology MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology QuotientIntegration
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances

universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 9000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {ψ : UnitaryAdditiveCharacter F}

private theorem integral_action {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (P : Kernel G ψ) (g : rationalPoints G) (f : Space G → A) :
    (∫ v, f (g • v) ∂P.dx) = ∫ v, f v ∂P.dx := by
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  let e := (linearEquivToContinuousAddEquiv (conjugation G g).toLinearEquiv).toHomeomorph
  have hp : MeasurePreserving e P.dx P.dx :=
    ⟨e.continuous.measurable, ((FourierProof.testFourier G ψ P).2.2.2.2.1 g).1⟩
  exact hp.integral_comp e.toMeasurableEquiv.measurableEmbedding f

/-- Equivariance in the test variable uses right invariance of just one quotient. -/
theorem J_hat_translate (P : Kernel G ψ) {y : Space G} (hy : Regular G y)
    (g : rationalPoints G) {t f : SchwartzBruhat (Space G)}
    (ht : ∀ v, t.val v = f.val (g⁻¹ • v)) : P.J y (P.hat t) = P.J y (P.hat f) := by
  obtain ⟨t',ht',hhat⟩ := ((FourierProof.testFourier G ψ P).2.2.2.2.1 g).2 f
  have he : t = t' := Subtype.ext (funext (fun v => (ht v).trans (ht' v).symm))
  subst t'
  simp only [Kernel.J, hy, ↓reduceDIte, ActionOrbital.orbitalIntegral]
  congr 1
  let H := stabilizer (rationalPoints G) y
  have hp := (P.measures y hy).compat.right_invariant g
  refine Eq.trans ?_ (hp.integral_comp (rightTranslate H g).toMeasurableEquiv.measurableEmbedding
    (ActionOrbital.orbitFunction (rationalPoints G) y (P.hat f).val))
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  induction q using Quotient.inductionOn with
  | h k =>
    change (P.hat t).val (k⁻¹ • y) = (P.hat f).val ((k * g)⁻¹ • y)
    rw [mul_inv_rev, mul_smul, hhat]

/-- Invariance of the test and a constant nontrivial change of phase imply
vanishing of its Fourier transform at the frequency in question. -/
theorem hat_zero (P : Kernel G ψ) (f : SchwartzBruhat (Space G)) (w : Space G)
    (g : rationalPoints G) (hf : ∀ v, f.val (g • v) = f.val v)
    (ζ : ℂ) (hζ : ζ ≠ 1)
    (hphase : ∀ v ∈ Function.support f.val, ψ.complex (P.pairing.form (g • v - v) w) = ζ) :
    (P.hat f).val w = 0 := by
  rw [(FourierProof.testFourier G ψ P).2.1]
  let b (v : Space G) := ψ.complex (P.pairing.form v w) * f.val v
  have he : ∀ v, b (g • v) = ζ * b v := by
    intro v
    unfold b
    rw [hf]
    by_cases hv : f.val v = 0
    · simp [hv]
    rw [show g • v = (g • v - v) + v by abel, map_add, LinearMap.add_apply,
      AddChar.map_add_eq_mul, hphase v hv, mul_assoc]
  have h := integral_action P g b
  simp only [he, integral_const_mul] at h
  exact (mul_eq_zero.mp (show (ζ - 1) * (∫ v, b v ∂P.dx) = 0 by
    rw [sub_mul, one_mul, h, sub_self])).resolve_left (sub_ne_zero.mpr hζ)

/-- An invariant average over any finite orbit, preserving Fourier orbital
integrals and supported in the union of the translated supports. -/
theorem average (hG : IsConnectedReductive G) (P : Kernel G ψ)
    (S : Subgroup (rationalPoints G)) (f : SchwartzBruhat (Space G))
    (hf : (∫ v, ‖f.val v‖ ∂P.dx) = 1)
    (hfin : {t : SchwartzBruhat (Space G) | ∃ g ∈ S, ∀ v, t.val v = f.val (g⁻¹ • v)}.Finite) :
    ∃ h : SchwartzBruhat (Space G), (∫ v, ‖h.val v‖ ∂P.dx) ≤ 1 ∧
      (∀ v ∈ Function.support h.val, ∃ g ∈ S, g⁻¹ • v ∈ Function.support f.val) ∧
      (∀ y : Space G, Regular G y → P.J y (P.hat f) = P.J y (P.hat h)) ∧
      ∀ g ∈ S, ∀ v, h.val (g • v) = h.val v := by
  classical
  have := (FourierProof.testFourier G ψ P).1
  let T := hfin.toFinset
  have hT (t : SchwartzBruhat (Space G)) : t ∈ T ↔ ∃ g ∈ S, ∀ v, t.val v = f.val (g⁻¹ • v) :=
    hfin.mem_toFinset
  have hne : T.Nonempty := ⟨f, (hT f).mpr ⟨1, S.one_mem, by simp⟩⟩
  have hn : (T.card : ℝ) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
  have hn' : (T.card : ℂ) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
  let h := (T.card : ℂ)⁻¹ • ∑ t ∈ T, t
  have he (v : Space G) : h.val v = (T.card : ℂ)⁻¹ * ∑ t ∈ T, t.val v := by
    simp only [h, Submodule.coe_smul, Submodule.coe_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hi (t : SchwartzBruhat (Space G)) : Integrable (fun v => ‖t.val v‖) P.dx :=
    (t.prop.1.continuous.integrable_of_hasCompactSupport t.prop.2).norm
  refine ⟨h, ?_, fun v hv => ?_, fun y hy => ?_, fun g hg v => ?_⟩
  · have hmass (t : SchwartzBruhat (Space G)) (ht : t ∈ T) : (∫ v, ‖t.val v‖ ∂P.dx) = 1 := by
      obtain ⟨g, -, ht'⟩ := (hT t).mp ht
      simp only [ht']
      exact (integral_action P g⁻¹ (fun v => ‖f.val v‖)).trans hf
    calc
      _ ≤ ∫ v, (T.card : ℝ)⁻¹ * ∑ t ∈ T, ‖t.val v‖ ∂P.dx := by
        refine integral_mono (hi h) ((integrable_finsetSum _ fun t _ => hi t).const_mul _)
          (fun v => ?_)
        rw [he, norm_mul, norm_inv, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ = 1 := by
        rw [integral_const_mul, integral_finsetSum T (fun t _ => hi t), Finset.sum_congr rfl hmass]
        simp [hn]
  · by_contra! hall
    apply hv
    rw [he, Finset.sum_eq_zero, mul_zero]
    intro t ht
    obtain ⟨g, hg, ht'⟩ := (hT t).mp ht
    rw [ht']
    exact not_ne_iff.mp (hall g hg)
  · obtain ⟨D,hD⟩ := DensityReduction.exists_dual_J P (P.converges hG) y
    have hJ : ∀ t ∈ T, D (P.hat t) = D (P.hat f) := by
      intro t ht
      obtain ⟨g, -, ht'⟩ := (hT t).mp ht
      rw [hD, hD, J_hat_translate P hy g ht']
    rw [← hD, ← hD]
    simp only [h, map_smul, map_sum, smul_eq_mul]
    rw [Finset.sum_congr rfl hJ, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hn', one_mul]
  · choose τ hτ using fun k => ((FourierProof.testFourier G ψ P).2.2.2.2.1 k).2
    have ht (k : rationalPoints G) (t : SchwartzBruhat (Space G)) (v : Space G) :
        (τ k t).val v = t.val (k⁻¹ • v) := (hτ k t).1 v
    have hmem (k : rationalPoints G) (hk : k ∈ S) (t) (ht' : t ∈ T) : τ k t ∈ T := by
      obtain ⟨l, hl, he'⟩ := (hT t).mp ht'
      refine (hT _).mpr ⟨k * l, S.mul_mem hk hl, fun x => ?_⟩
      rw [ht, he', mul_inv_rev, mul_smul]
    rw [he, he]
    congr 1
    refine Finset.sum_nbij' (τ g⁻¹) (τ g) (hmem _ (S.inv_mem hg)) (hmem _ hg) ?_ ?_ ?_
    · intro t _
      exact Subtype.ext (funext fun x => by simp only [ht, inv_inv, smul_inv_smul])
    · intro t _
      exact Subtype.ext (funext fun x => by simp only [ht, inv_inv, inv_smul_smul])
    · intro t _
      rw [ht, inv_inv]

local instance : NontriviallyNormedField F := LocalGalois.localNormedField F
local instance : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
local instance : CompleteSpace F := LocalGalois.localNormedField_complete F
local notation "E" => coordinateEquiv (finiteCoordinates G) F

omit [CharZero F] in
private theorem dist_action {g : rationalPoints G}
    (hg : ∀ v : Space G, ‖E (g • v)‖ = ‖E v‖) (v z : Space G) :
    dist (E (g • v)) (E (g • z)) = dist (E v) (E z) := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, ← map_sub,
    ← show g • (v - z) = g • v - g • z from (conjugation G g).map_sub v z, hg]

/-- Isometries preserving a closed coordinate ball. -/
def ballGroup (z : Space G) (R : ℝ) (hR : 0 ≤ R) : Subgroup (rationalPoints G) where
  carrier := {g | (∀ v : Space G, ‖E (g • v)‖ = ‖E v‖) ∧ ‖E (g • z - z)‖ ≤ R}
  one_mem' := by simp [hR]
  mul_mem' := by
    rintro g k ⟨hg, hz⟩ ⟨hk, hz'⟩
    refine ⟨fun v => by rw [mul_smul, hg, hk], ?_⟩
    rw [mul_smul, map_sub, ← dist_eq_norm]
    refine (IsUltrametricDist.dist_triangle_max _ (E (g • z)) _).trans (max_le ?_ ?_)
    · rwa [dist_action hg, dist_eq_norm, ← map_sub]
    · rwa [dist_eq_norm, ← map_sub]
  inv_mem' := by
    rintro g ⟨hg, hz⟩
    refine ⟨fun v => by rw [← hg (g⁻¹ • v), smul_inv_smul], ?_⟩
    rw [map_sub, ← dist_eq_norm, ← dist_action hg, smul_inv_smul, dist_comm, dist_eq_norm,
      ← map_sub]
    exact hz

private theorem finite_translates (z : Space G) {s R : ℝ} (hs : 0 < s) (hR : 0 ≤ R)
    (f : SchwartzBruhat (Space G)) (b : ℂ)
    (hf : ∀ v, f.val v = b * (Metric.ball (E z) s).indicator (fun _ => (1 : ℂ)) (E v)) :
    {t : SchwartzBruhat (Space G) | ∃ g ∈ ballGroup z R hR,
      ∀ v, t.val v = f.val (g⁻¹ • v)}.Finite := by
  classical
  let : ProperSpace F := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  let B := Metric.closedBall (E z) R
  let : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let φ (x : B) (v : Space G) := b * (Metric.ball x.val s).indicator (fun _ => (1 : ℂ)) (E v)
  have hφ : IsLocallyConstant φ := by
    refine (IsLocallyConstant.iff_exists_open _).mpr fun x => ⟨Subtype.val ⁻¹' Metric.ball x.val s,
      Metric.isOpen_ball.preimage continuous_subtype_val, Metric.mem_ball_self hs, fun y hy => ?_⟩
    have he : Metric.ball x.val s = Metric.ball y.val s := IsUltrametricDist.ball_eq_of_mem hy
    funext v
    unfold φ
    rw [he]
  refine Set.Finite.of_finite_image (f := fun t : SchwartzBruhat (Space G) => t.val) ?_
    Subtype.val_injective.injOn
  apply hφ.range_finite.subset
  rintro _ ⟨t, ⟨g, hg, ht⟩, rfl⟩
  have hgz : E (g • z) ∈ B := by
    unfold B
    rw [Metric.mem_closedBall, dist_eq_norm, ← map_sub]
    exact hg.2
  refine ⟨⟨E (g • z), hgz⟩, funext fun v => ?_⟩
  have he : E v ∈ Metric.ball (E (g • z)) s ↔ E (g⁻¹ • v) ∈ Metric.ball (E z) s := by
    rw [Metric.mem_ball, Metric.mem_ball, ← dist_action hg.1 (g⁻¹ • v) z, smul_inv_smul]
  change b * (Metric.ball (E (g • z)) s).indicator (fun _ => (1 : ℂ)) (E v) = t.val v
  rw [ht, hf]
  by_cases hv : E v ∈ Metric.ball (E (g • z)) s
  · rw [Set.indicator_of_mem hv, Set.indicator_of_mem (he.mp hv)]
  · rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem (mt he.mpr hv)]

/-- An arbitrarily small unit mass test and a replacement invariant under
isometries preserving the larger ball. -/
theorem exists_test_average (hG : IsConnectedReductive G) (P : Kernel G ψ)
    (z : Space G) (hz : Regular G z) (V : Set (Space G)) (hV : V ∈ 𝓝 z)
    (R : ℝ) (hR : 0 < R) :
    ∃ f h : SchwartzBruhat (Space G), Function.support f.val ⊆ V ∧
      (∫ v, f.val v ∂P.dx) = 1 ∧ (∫ v, ‖h.val v‖ ∂P.dx) ≤ 1 ∧
      (∀ v ∈ Function.support h.val, Regular G v ∧
        lieDiscriminantFactor F v = lieDiscriminantFactor F z ∧ ‖E (v - z)‖ ≤ R) ∧
      (∀ y : Space G, Regular G y → P.J y (P.hat f) = P.J y (P.hat h)) ∧
      ∀ g ∈ ballGroup z R hR.le, ∀ v, h.val (g • v) = h.val v := by
  classical
  let : ProperSpace F := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  have : P.dx.IsAddHaarMeasure := (FourierProof.testFourier G ψ P).1
  have hE : Continuous (E) := IsModuleTopology.continuous_of_linearMap (E).toLinearMap
  have hEi : Continuous (E).symm := IsModuleTopology.continuous_of_linearMap (E).symm.toLinearMap
  let W := {v : Space G | v ∈ V ∧ Regular G v ∧ lieDiscriminantFactor F v = lieDiscriminantFactor F z}
  have hW : W ∈ 𝓝 z := by
    filter_upwards [hV, RegularLocal.eventually_regular hG z hz] with v hv hv'
    exact ⟨hv, hv'.1, hv'.2.1⟩
  have hpre : (E).symm ⁻¹' W ∈ 𝓝 (E z) :=
    hEi.continuousAt.preimage_mem_nhds (by simpa only [LinearEquiv.symm_apply_apply] using hW)
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hpre
  let s := min δ R
  have hs : 0 < s := lt_min hδ hR
  let U := E ⁻¹' Metric.ball (E z) s
  have hzU : z ∈ U := Metric.mem_ball_self hs
  have hU : IsClopen U := (IsUltrametricDist.isClopen_ball _ _).preimage hE
  have hUc : IsCompact U := by
    have hc := (isCompact_closedBall (E z) s).of_isClosed_subset
      (IsUltrametricDist.isClosed_ball _ _) Metric.ball_subset_closedBall
    apply (hc.image hEi).of_isClosed_subset hU.isClosed
    exact fun v hv => ⟨E v, hv, (E).symm_apply_apply v⟩
  have hUW : U ⊆ W := by
    intro v hv
    have hm : (E).symm (E v) ∈ W := hsub (Metric.ball_subset_ball (min_le_left δ R) hv)
    rwa [LinearEquiv.symm_apply_apply] at hm
  let f : SchwartzBruhat (Space G) := (P.dx.real U : ℂ)⁻¹ • Hecke.TestFunction.characteristic hU hUc
  have hp : 0 < P.dx.real U := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (hU.isOpen.measure_pos P.dx ⟨z, hzU⟩).ne' hUc.measure_lt_top.ne
  have hf (v) : f.val v = (P.dx.real U : ℂ)⁻¹ * U.indicator (fun _ => (1 : ℂ)) v := rfl
  have hfs : Function.support f.val ⊆ U := by
    intro v hv
    by_contra h
    exact hv (by rw [hf, Set.indicator_of_notMem h, mul_zero])
  have hf1 : (∫ v, f.val v ∂P.dx) = 1 := by
    change (∫ v, (P.dx.real U : ℂ)⁻¹ * U.indicator (fun _ => (1 : ℂ)) v ∂P.dx) = 1
    rw [integral_const_mul, integral_indicator_const _ hU.isOpen.measurableSet,
      Complex.real_smul, mul_one, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hp.ne')]
  have hfn : (∫ v, ‖f.val v‖ ∂P.dx) = 1 := by
    have he (v) : ‖f.val v‖ = (P.dx.real U)⁻¹ * U.indicator (fun _ => (1 : ℝ)) v := by
      rw [hf, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
      by_cases hv : v ∈ U <;> simp [hv]
    simp only [he]
    rw [integral_const_mul, integral_indicator_const _ hU.isOpen.measurableSet,
      smul_eq_mul, mul_one, inv_mul_cancel₀ hp.ne']
  have hfin := finite_translates z hs hR.le f (P.dx.real U : ℂ)⁻¹ (fun v => by
    rw [hf]
    by_cases hv : E v ∈ Metric.ball (E z) s <;> simp [U, hv])
  obtain ⟨h,hh,hhs,hJ,hinv⟩ := average hG P _ f hfn hfin
  refine ⟨f, h, fun v hv => (hUW (hfs hv)).1, hf1, hh, fun v hv => ?_, hJ, hinv⟩
  obtain ⟨g,hg,hv'⟩ := hhs v hv
  have hw := (hUW (hfs hv')).2
  refine ⟨by simpa only [smul_inv_smul] using RegularLocal.regular_smul g hw.1, ?_, ?_⟩
  · have he := hw.2
    rw [lieDiscriminantFactor, LeviDescentActual.lieDiscriminant_smul_rational] at he
    exact he
  · rw [map_sub, ← dist_eq_norm]
    refine (IsUltrametricDist.dist_triangle_max _ (E (g • z)) _).trans (max_le ?_ ?_)
    · have hdist := dist_action hg.1 (g⁻¹ • v) z
      rw [smul_inv_smul] at hdist
      rw [hdist]
      exact (Metric.mem_ball.mp (hfs hv')).le.trans (min_le_right δ R)
    · rw [dist_eq_norm, ← map_sub]
      exact hg.2

end Langlands.Endoscopy.LieKernel.OrbitPhase

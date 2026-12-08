import Langlands.Covering.CentralCoverUniformGrowthEvaluation
import Langlands.Covering.GenuineEnvelopingDerivatives
import Langlands.Covering.KazhdanPatterson.KPCoverEisensteinInstance
import Langlands.Global.GeneralLinearInfiniteAdelicEnveloping
import Langlands.Global.AdelicRepresentationHeightPropernessProof
import Langlands.Automorphic.GroupSchemePositiveMatrixEmbedding
import Langlands.Automorphic.GroupSchemeActualDifferential
import Langlands.GroupScheme.GeneralLinearRelativeDimension

/-!
# Functions of uniform moderate growth on covers of `GL_r(𝔸)` as matrix-group functions

Let `p : E → GL_r(𝔸_K)` be a homomorphism from a topological group, and `π : E → GL_r(𝔸_K)` the
same map with values in the adelic points of the group scheme `GL_r`. The spaces
`UniformGrowthFrechetSpace` of right `L`-invariant functions of uniform moderate growth on
`σ(GL_r(K)) \ E` are defined with plot-smooth archimedean slices on the scheme points and the
enveloping algebra of their Lie algebra. This module reads their elements in the matrix-group
language of `Langlands.Covering.GenuineAutomorphic`. It constructs the evaluation of an enveloping
derivative at a point as a continuous linear form (`envelopingDerivativeCLM`) and the underlying
function as a continuous linear map into `C(E, ℂ)` with the compact-open topology
(`toContinuousMapCLM`). The module `KPEisensteinLocalRegularizationReduction` composes the latter
with the Borel domain average to obtain the Borel constant term at a point as a continuous linear
form.
-/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry Filter Topology
open Langlands.Global Langlands.Covering Langlands.Covering.CentralCover
open Langlands.Global.InfiniteAdelicGroupPoints (plotSmoothEnvelopingAction)
open Langlands.Automorphic.GroupSchemeFunctions
  (AdelicDifferentialCommutator InfinitePlotSmoothFunctions)
open scoped CategoryTheory.MonObj ENNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

variable {K : Type u} [Field K] [NumberField K] {r : ℕ}
  {E : Type v} [Group E] (p : E →* AdelicGL K r)

/-- A homomorphism to `GL_r(𝔸_K)` read with values in the adelic points of the group scheme
`GL_r`. -/
def linearSchemeProjection : E →* AdelicGroupPoints K (kpLinearScheme K r) :=
  (GeneralLinearGroupPoints.adelicEquiv K r).symm.toMonoidHom.comp p

theorem adelicHomeomorph_linearSchemeProjection (y : E) :
    GeneralLinearGroupPoints.adelicHomeomorph K r (linearSchemeProjection p y) = p y :=
  (GeneralLinearGroupPoints.adelicEquiv K r).apply_symm_apply (p y)

variable [TopologicalSpace E]

/-- An archimedean slice on the scheme points is the same slice on the matrix points. -/
theorem isArchimedeanSlice_linearSchemeProjection_iff {φ : E → ℂ} (e : E)
    (h : InfiniteAdelicGroupPoints K (kpLinearScheme K r) → ℂ) :
    CentralCover.IsArchimedeanSlice (linearSchemeProjection p) φ e h ↔
      GenuineAutomorphic.IsArchimedeanSlice p φ e
        (fun x => h ((GeneralLinearGroupPoints.infiniteHomeomorph K r).symm x)) := by
  constructor
  · intro hs
    filter_upwards [hs] with y hy x hxy
    apply hy
    apply (GeneralLinearGroupPoints.adelicHomeomorph K r).injective
    rw [GeneralLinearGroupPoints.adelicHomeomorph_ofInfinite, ContinuousMulEquiv.apply_symm_apply,
      adelicHomeomorph_linearSchemeProjection]
    exact hxy
  · intro hs
    filter_upwards [hs] with y hy x hxy
    have he : p y = AdelicGL.ofInfinite K r (GeneralLinearGroupPoints.infiniteHomeomorph K r x) := by
      rw [← GeneralLinearGroupPoints.adelicHomeomorph_ofInfinite, ← hxy,
        adelicHomeomorph_linearSchemeProjection]
    simpa only [ContinuousMulEquiv.symm_apply_apply] using hy _ he

section Frechet

variable {N d : ℕ} (hsmooth : SmoothOfRelativeDimension d (kpLinearScheme K r).X.hom)
  (hcalc : AdelicDifferentialCommutator K (kpLinearScheme K r) hsmooth)
  (rho : GroupScheme.MatrixRepresentation (kpLinearScheme K r) (Fin N))
  (s : AdelicGroupPoints.rationalSubgroup K (kpLinearScheme K r) →* E)
  (hN : 0 < N) (hrho : GroupScheme.IsClosedSubgroup rho) (R : ℝ) (L : Subgroup E)

local notation "𝔉" => UniformGrowthFrechetSpace hsmooth hcalc rho (linearSchemeProjection p) s hN
  hrho R L

local notation "toF" => UniformGrowthFrechetSpace.toFun hsmooth hcalc rho
  (linearSchemeProjection p) s hN hrho R L

theorem continuous_toFun (f : 𝔉) : Continuous (toF f) :=
  (f : uniformGrowthLevelSubmodule hsmooth hcalc rho (linearSchemeProjection p) s R L).property.2.1

theorem isLeftInvariantUnder_toFun (f : 𝔉) : IsLeftInvariantUnder s.range (toF f) :=
  (f : uniformGrowthLevelSubmodule hsmooth hcalc rho (linearSchemeProjection p) s R L).property.1

theorem isRightInvariantUnder_toFun (f : 𝔉) : IsRightInvariantUnder L (toF f) :=
  (f : uniformGrowthLevelSubmodule hsmooth hcalc rho (linearSchemeProjection p) s R L).property.2.2.1

/-- The chosen slice of an element, as a smooth function on the archimedean matrix group, is an
archimedean slice for `p`. -/
theorem isArchimedeanSlice_sliceFamily (f : 𝔉) (e : E) :
    GenuineAutomorphic.IsArchimedeanSlice p (toF f) e
      (GeneralLinearGroupPoints.plotSmoothGeneralLinearEquiv K r
        (sliceFamily hsmooth hcalc rho (linearSchemeProjection p) s hN hrho R L f e)).val :=
  (isArchimedeanSlice_linearSchemeProjection_iff p e _).mp
    (sliceFamily_isArchimedeanSlice hsmooth hcalc rho (linearSchemeProjection p) s hN hrho R L f e)

theorem isArchimedeanSmooth_toFun (f : 𝔉) : GenuineAutomorphic.IsArchimedeanSmooth p (toF f) :=
  fun e => ⟨_, isArchimedeanSlice_sliceFamily p hsmooth hcalc rho s hN hrho R L f e⟩

theorem hasFiniteLevel_toFun (hL : IsFiniteLevelSubgroup (linearSchemeProjection p) L) (f : 𝔉) :
    GenuineAutomorphic.HasFiniteLevel p (toF f) := by
  obtain ⟨-, V, hV, hVL⟩ := hL
  filter_upwards [hV] with y hy hinf e
  refine isRightInvariantUnder_toFun p hsmooth hcalc rho s hN hrho R L f y (hVL y hy ?_) e
  apply (GeneralLinearGroupPoints.infiniteHomeomorph K r).injective
  rw [GeneralLinearGroupPoints.infiniteHomeomorph_infinite, adelicHomeomorph_linearSchemeProjection,
    hinf, map_one]

/-- An enveloping derivative of an element at a point, computed on its chosen slice with the
enveloping algebra of the scheme points. -/
theorem envelopingDerivative_toFun (hp : IsOpenMap p) (a : ArchimedeanGL.EnvelopingAlgebra K r)
    (f : 𝔉) (e : E) :
    GenuineAutomorphic.envelopingDerivative p a (toF f) e =
      (plotSmoothEnvelopingAction K (kpLinearScheme K r) hsmooth hcalc
        ((GeneralLinearGroupPoints.infiniteEnvelopingEquiv K r hsmooth hcalc).symm a)
        (sliceFamily hsmooth hcalc rho (linearSchemeProjection p) s hN hrho R L f e)).val 1 := by
  rw [GenuineAutomorphic.envelopingDerivative_eq_of_slice hp a
    (isArchimedeanSlice_sliceFamily p hsmooth hcalc rho s hN hrho R L f e)]
  have he := congrArg (fun h : ArchimedeanGL.SmoothFunctions K r => h.val 1)
    (GeneralLinearGroupPoints.plotSmoothGeneralLinearEquiv_envelopingAction K r hsmooth hcalc
      ((GeneralLinearGroupPoints.infiniteEnvelopingEquiv K r hsmooth hcalc).symm a)
      (sliceFamily hsmooth hcalc rho (linearSchemeProjection p) s hN hrho R L f e))
  simp only [AlgEquiv.apply_symm_apply] at he
  rw [← he, GeneralLinearGroupPoints.plotSmoothGeneralLinearEquiv_apply, map_one]

/-- Uniform moderate growth for the adelic matrix height, when a power of the norm of the
embedding `rho` is bounded by a power of that height. -/
theorem hasUniformModerateGrowth_toFun (hp : IsOpenMap p)
    (hheight : ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ e : E,
      RepresentationGrowth.adelicSourceNorm K (kpLinearScheme K r) rho
          (linearSchemeProjection p e) ^ R ≤
        C * AdelicMatrixHeight.height K r (p e) ^ k)
    (f : 𝔉) : GenuineAutomorphic.HasUniformModerateGrowth p (toF f) := by
  obtain ⟨C₀, hC₀, k, hk⟩ := hheight
  refine ⟨k, fun a => ?_⟩
  obtain ⟨C, hC⟩ := (Classical.choose_spec
    (f : uniformGrowthLevelSubmodule hsmooth hcalc rho (linearSchemeProjection p) s R L).property.2.2.2).2
      ((GeneralLinearGroupPoints.infiniteEnvelopingEquiv K r hsmooth hcalc).symm a)
  refine ⟨max C 0 * C₀, mul_nonneg (le_max_right _ _) hC₀, fun e => ?_⟩
  rw [envelopingDerivative_toFun p hsmooth hcalc rho s hN hrho R L hp]
  have hw : 0 ≤ RepresentationGrowth.adelicSourceNorm K (kpLinearScheme K r) rho
      (linearSchemeProjection p e) ^ R :=
    Real.rpow_nonneg (RepresentationGrowth.adelicSourceNorm_pos K _ rho hN _).le R
  calc _ ≤ C * RepresentationGrowth.adelicSourceNorm K (kpLinearScheme K r) rho
          (linearSchemeProjection p e) ^ R := hC e
    _ ≤ max C 0 * RepresentationGrowth.adelicSourceNorm K (kpLinearScheme K r) rho
          (linearSchemeProjection p e) ^ R := mul_le_mul_of_nonneg_right (le_max_left _ _) hw
    _ ≤ max C 0 * (C₀ * AdelicMatrixHeight.height K r (p e) ^ k) :=
          mul_le_mul_of_nonneg_left (hk e) (le_max_right _ _)
    _ = max C 0 * C₀ * AdelicMatrixHeight.height K r (p e) ^ k := (mul_assoc _ _ _).symm

/-- For a covering map, the enveloping derivative by `a` at the point `e` as a continuous linear
form. -/
def envelopingDerivativeCLM (hπ : IsCoveringMap (linearSchemeProjection p))
    (a : ArchimedeanGL.EnvelopingAlgebra K r) (e : E) : 𝔉 →L[ℂ] ℂ :=
  ((RepresentationGrowth.adelicSourceNorm K (kpLinearScheme K r) rho
      (linearSchemeProjection p e) ^ R : ℝ) : ℂ) •
    (lp.evalCLM ℂ (fun _ : E => ℂ) ∞ e).comp
      (weightedDerivativeCLM hsmooth hcalc rho (linearSchemeProjection p) s hN hrho R L hπ
        ((GeneralLinearGroupPoints.infiniteEnvelopingEquiv K r hsmooth hcalc).symm a))

theorem envelopingDerivativeCLM_apply (hp : IsOpenMap p)
    (hπ : IsCoveringMap (linearSchemeProjection p)) (a : ArchimedeanGL.EnvelopingAlgebra K r)
    (e : E) (f : 𝔉) :
    envelopingDerivativeCLM p hsmooth hcalc rho s hN hrho R L hπ a e f =
      GenuineAutomorphic.envelopingDerivative p a (toF f) e := by
  have hne : ((RepresentationGrowth.adelicSourceNorm K (kpLinearScheme K r) rho
      (linearSchemeProjection p e) ^ R : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr
      (Real.rpow_pos_of_pos (RepresentationGrowth.adelicSourceNorm_pos K _ rho hN _) R).ne'
  rw [envelopingDerivative_toFun p hsmooth hcalc rho s hN hrho R L hp]
  change ((RepresentationGrowth.adelicSourceNorm K (kpLinearScheme K r) rho
      (linearSchemeProjection p e) ^ R : ℝ) : ℂ) * weightedDerivative hsmooth hcalc rho
      (linearSchemeProjection p) s hN hrho R L
      ((GeneralLinearGroupPoints.infiniteEnvelopingEquiv K r hsmooth hcalc).symm a) f e = _
  rw [weightedDerivative_apply, mul_comm, mul_assoc, inv_mul_cancel₀ hne, mul_one]

/-- For continuous `p`, an element as a continuous function, a continuous linear map into the
continuous functions on `E` with the compact-open topology. -/
def toContinuousMapCLM (hpc : Continuous p) : 𝔉 →L[ℂ] C(E, ℂ) where
  toFun f := ⟨toF f, continuous_toFun p hsmooth hcalc rho s hN hrho R L f⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by
    have hnorm : Continuous (RepresentationGrowth.adelicSourceNorm K (kpLinearScheme K r) rho) := by
      let c : ℝ := (N : ℝ) ^ (∑ v : NumberField.InfinitePlace K, v.mult)
      have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
      have hc : 0 < c := by positivity
      have heq : RepresentationGrowth.adelicSourceNorm K (kpLinearScheme K r) rho = fun g =>
          c⁻¹ * RepresentationGrowth.adelicHeight K (kpLinearScheme K r) rho g := by
        funext g
        rw [RepresentationGrowth.adelicHeight_eq_scalar_mul_sourceNorm]
        change _ = c⁻¹ * (c * _)
        rw [inv_mul_cancel_left₀ hc.ne']
      rw [heq]
      exact continuous_const.mul (RepresentationGrowth.continuous_adelicHeight K _ rho hN)
    have hπc : Continuous (linearSchemeProjection p) :=
      (GeneralLinearGroupPoints.adelicHomeomorph K r).symm.continuous.comp hpc
    have hw : Continuous fun e : E => ((RepresentationGrowth.adelicSourceNorm K
        (kpLinearScheme K r) rho (linearSchemeProjection p e) ^ R : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp ((hnorm.comp hπc).rpow_const fun e =>
        Or.inl (RepresentationGrowth.adelicSourceNorm_pos K _ rho hN _).ne')
    refine continuous_iff_continuousAt.2 fun f₀ => ?_
    rw [ContinuousAt, ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
    intro C hC
    obtain ⟨M, hM⟩ := (hC.image hw).isBounded.exists_norm_le
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hM' : 0 < max M 0 + 1 := by positivity
    have hT := (continuous_weightedDerivative hsmooth hcalc rho (linearSchemeProjection p) s hN hrho
      R L 1).continuousAt (x := f₀)
    filter_upwards [Metric.tendsto_nhds.mp hT (ε / (max M 0 + 1)) (by positivity)] with f hf e he
    change dist (toF f₀ e) (toF f e) < ε
    rw [toFun_apply_eq_weight_mul, toFun_apply_eq_weight_mul, dist_eq_norm, ← mul_sub, norm_mul]
    have h1 : ‖((RepresentationGrowth.adelicSourceNorm K (kpLinearScheme K r) rho
        (linearSchemeProjection p e) ^ R : ℝ) : ℂ)‖ ≤ max M 0 + 1 :=
      (hM _ ⟨e, he, rfl⟩).trans (by linarith [le_max_left M 0])
    have h2 : ‖weightedDerivative hsmooth hcalc rho (linearSchemeProjection p) s hN hrho R L 1 f₀ e -
        weightedDerivative hsmooth hcalc rho (linearSchemeProjection p) s hN hrho R L 1 f e‖ ≤
        dist (weightedDerivative hsmooth hcalc rho (linearSchemeProjection p) s hN hrho R L 1 f)
          (weightedDerivative hsmooth hcalc rho (linearSchemeProjection p) s hN hrho R L 1 f₀) := by
      rw [dist_comm, dist_eq_norm]
      have h := lp.norm_apply_le_norm (E := fun _ : E => ℂ) ENNReal.top_ne_zero
        (weightedDerivative hsmooth hcalc rho (linearSchemeProjection p) s hN hrho R L 1 f₀ -
          weightedDerivative hsmooth hcalc rho (linearSchemeProjection p) s hN hrho R L 1 f) e
      simpa only [lp.coeFn_sub, Pi.sub_apply] using h
    calc _ ≤ (max M 0 + 1) * dist
          (weightedDerivative hsmooth hcalc rho (linearSchemeProjection p) s hN hrho R L 1 f)
          (weightedDerivative hsmooth hcalc rho (linearSchemeProjection p) s hN hrho R L 1 f₀) :=
          mul_le_mul h1 h2 (norm_nonneg _) hM'.le
      _ < (max M 0 + 1) * (ε / (max M 0 + 1)) := mul_lt_mul_of_pos_left hf hM'
      _ = ε := by field_simp

theorem toContinuousMapCLM_apply (hpc : Continuous p) (f : 𝔉) (e : E) :
    toContinuousMapCLM p hsmooth hcalc rho s hN hrho R L hpc f e = toF f e :=
  rfl

end Frechet

/-- The general linear group scheme `GL_r` over `K` has a closed matrix embedding of positive size
each real power of whose adelic norm is bounded by a constant times a natural power of the adelic
matrix height. For `r > 0` the standard representation works, its norm being a constant multiple of
the height; for `r = 0` the adelic group is trivial and any closed embedding of positive size
works. -/
theorem exists_kpMatrixEmbedding (K : Type u) [Field K] [NumberField K] (r : ℕ) :
    ∃ (N : ℕ) (rho : GroupScheme.MatrixRepresentation (kpLinearScheme K r) (Fin N)),
      0 < N ∧ GroupScheme.IsClosedSubgroup rho ∧ ∀ R : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ,
        ∀ g : AdelicGroupPoints K (kpLinearScheme K r),
          RepresentationGrowth.adelicSourceNorm K (kpLinearScheme K r) rho g ^ R ≤
            C * AdelicMatrixHeight.height K r
              (GeneralLinearGroupPoints.adelicHomeomorph K r g) ^ k := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have hsmooth := GroupScheme.GeneralLinear.smoothOfRelativeDimensionStatement (Fin 0)
      (CommRingCat.of K)
    obtain ⟨N, rho, hN, hrho, -⟩ :=
      Automorphic.GroupSchemeFunctions.exists_positiveMatrixEmbedding_of_isClosedSubgroup
        (GroupScheme.MatrixRepresentation.standard (Fin 0) (CommRingCat.of K))
        (by change IsClosedImmersion (𝟙 (kpLinearScheme K 0).X.left); infer_instance)
        hsmooth
        (Automorphic.GroupSchemeFunctions.adelicDifferentialCommutator_of_smooth K
          (kpLinearScheme K 0) hsmooth)
    have hsub : Subsingleton (AdelicGroupPoints K (kpLinearScheme K 0)) := by
      refine ⟨fun a b => (GeneralLinearGroupPoints.adelicEquiv K 0).injective ?_⟩
      exact Units.ext (Matrix.ext fun i => Fin.elim0 i)
    refine ⟨N, rho, hN, hrho, fun R => ⟨RepresentationGrowth.adelicSourceNorm K _ rho 1 ^ R,
      Real.rpow_nonneg (RepresentationGrowth.adelicSourceNorm_pos K _ rho hN 1).le R, 0,
      fun g => ?_⟩⟩
    rw [Subsingleton.elim g 1, pow_zero, mul_one]
  · refine ⟨r, GroupScheme.MatrixRepresentation.standard (Fin r) (CommRingCat.of K), hr,
      by change IsClosedImmersion (𝟙 (kpLinearScheme K r).X.left); infer_instance,
      fun R => ?_⟩
    have hc : (0 : ℝ) < (r : ℝ) ^ (∑ v : NumberField.InfinitePlace K, v.mult) :=
      pow_pos (Nat.cast_pos.mpr hr) _
    have hc' : (0 : ℝ) ≤ ((r : ℝ) ^ (∑ v : NumberField.InfinitePlace K, v.mult))⁻¹ :=
      inv_nonneg.mpr hc.le
    refine ⟨((r : ℝ) ^ (∑ v : NumberField.InfinitePlace K, v.mult))⁻¹ ^ R,
      Real.rpow_nonneg hc' R, ⌈max R 0⌉₊, fun g => ?_⟩
    have hx : 1 ≤ AdelicMatrixHeight.height K r (GeneralLinearGroupPoints.adelicHomeomorph K r g) :=
      AdelicMatrixHeight.one_le_height K r hr _
    have hs : RepresentationGrowth.adelicSourceNorm K (kpLinearScheme K r)
        (GroupScheme.MatrixRepresentation.standard (Fin r) (CommRingCat.of K)) g =
        ((r : ℝ) ^ (∑ v : NumberField.InfinitePlace K, v.mult))⁻¹ *
          AdelicMatrixHeight.height K r (GeneralLinearGroupPoints.adelicHomeomorph K r g) := by
      rw [RepresentationGrowth.adelicSourceNorm_standard,
        AdelicMatrixHeight.height_eq_scalar_mul_sourceNorm, inv_mul_cancel_left₀ hc.ne']
    rw [hs, Real.mul_rpow hc' (zero_le_one.trans hx)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hc' R)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx ((le_max_left R 0).trans (Nat.le_ceil _))

end Langlands.KazhdanPatterson

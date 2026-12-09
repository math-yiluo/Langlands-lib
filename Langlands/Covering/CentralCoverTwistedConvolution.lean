import Langlands.Covering.CentralCoverConvolutionPowers
import Langlands.Covering.CentralCoverEisensteinSeries
import Langlands.Global.AdelicTwistedConvolution

/-! # Entire covering convolution equations from a finite model -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory MeasureTheory Set Topology
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Analysis.SeveralComplex

variable {F : Type u} [Field F] [NumberField F]
  {G P : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine P.X.left]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left]
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K)
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} (hπ : IsFiniteCentralCovering π)

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

/-- The parameter twist acts as a linear equivalence on continuous functions on the covering. -/
def coverContinuousParameterTwist (lam : ComplexCharacterParameter F P) :
    C(E, ℂ) ≃ₗ[ℂ] C(E, ℂ) where
  toFun f := ⟨parameterTwist hK π f lam,
    f.continuous.mul ((hK.continuous_heightPower lam).comp hπ.isCoveringMap.continuous)⟩
  invFun f := ⟨fun x => f x / hK.heightPower lam (π x),
    f.continuous.div ((hK.continuous_heightPower lam).comp hπ.isCoveringMap.continuous)
      (fun x => hK.heightPower_ne_zero lam (π x))⟩
  left_inv f := by
    ext x
    exact mul_div_cancel_right₀ (f x) (hK.heightPower_ne_zero lam (π x))
  right_inv f := by
    ext x
    exact div_mul_cancel₀ (f x) (hK.heightPower_ne_zero lam (π x))
  map_add' f g := by
    ext x
    exact add_mul (f x) (g x) (hK.heightPower lam (π x))
  map_smul' c f := by
    ext x
    exact mul_assoc c (f x) (hK.heightPower lam (π x))

/-- Pointwise convolution of a covering parameter twist by a continuous compactly supported
kernel is entire in the linear parameter coordinates. -/
theorem differentiable_coverRightConvolution_parameterTwist {n : ℕ}
    (e : (Fin n → ℂ) →ₗ[ℂ] ComplexCharacterParameter F P) {h f : E → ℂ}
    (hh : Continuous h) (hc : HasCompactSupport h) (hf : Continuous f) (x : E) :
    Differentiable ℂ (fun s => coverRightConvolution hπ h (parameterTwist hK π f (e s)) x) := by
  let := hπ.locallyCompactSpace
  let := isHaarMeasure_coverHaarMeasure hπ
  let measure := coverHaarMeasure hπ
  let integrand (s : Fin n → ℂ) (g : E) := h g * (f (x * g) * hK.heightPower (e s) (π (x * g)))
  have hcont : Continuous (fun z : (Fin n → ℂ) × E => integrand z.1 z.2) := by
    have hmul : Continuous (fun z : (Fin n → ℂ) × E => x * z.2) :=
      continuous_const.mul continuous_snd
    have hpow : Continuous (fun z : (Fin n → ℂ) × E => hK.heightPower (e z.1) (π (x * z.2))) :=
      Complex.continuous_exp.comp ((continuous_complexParameterPairing_coordinates e).comp
        (continuous_fst.prodMk (hK.continuous_height.comp (hπ.isCoveringMap.continuous.comp hmul))))
    exact (hh.comp continuous_snd).mul ((hf.comp hmul).mul hpow)
  have hdiff (g : E) : Differentiable ℂ (fun s => integrand s g) :=
    (differentiable_const _).mul ((differentiable_const _).mul
      (hK.differentiable_heightPower e (π (x * g))))
  let restricted := measure.restrict (tsupport h)
  have : IsFiniteMeasure restricted := isFiniteMeasure_restrict.2 hc.isCompact.measure_lt_top.ne
  have hd : DifferentiableOn ℂ (fun s => ∫ g, integrand s g ∂restricted) univ := by
    refine differentiableOn_integral_of_bounded restricted integrand isOpen_univ
      (fun g => (hdiff g).differentiableOn) (fun s _ => ?_) (fun S _ hS => ?_)
    · exact (hcont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · obtain ⟨M, hM⟩ := (hS.prod hc.isCompact).exists_bound_of_continuousOn hcont.continuousOn
      refine ⟨max 0 M, fun s hs g => ?_⟩
      by_cases hg : g ∈ tsupport h
      · exact (hM (s, g) ⟨hs, hg⟩).trans (le_max_right _ _)
      · simp only [integrand, image_eq_zero_of_notMem_tsupport hg, zero_mul, norm_zero, le_max_iff,
          le_refl, true_or]
  have heq : (fun s => ∫ g, integrand s g ∂restricted) =
      fun s => coverRightConvolution hπ h (parameterTwist hK π f (e s)) x := by
    funext s
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro g hg
    simp [integrand, image_eq_zero_of_notMem_tsupport hg]
  rwa [heq, differentiableOn_univ] at hd

variable {d : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth)

/-- Convolution transported by the parameter twist to the untwisted space. -/
def coverTwistedConvolutionEnd {h : E → ℂ} (hh : IsCoverTestFunction π h)
    (lam : ComplexCharacterParameter F P) : Module.End ℂ C(E, ℂ) :=
  (coverContinuousParameterTwist hK hπ lam).symm.toLinearMap.comp
    ((coverRightConvolutionEnd hπ hsmooth hcalc hh).comp (coverContinuousParameterTwist hK hπ lam).toLinearMap)

@[simp]
theorem coverTwistedConvolutionEnd_apply {h : E → ℂ} (hh : IsCoverTestFunction π h)
    (lam : ComplexCharacterParameter F P) (f : C(E, ℂ)) (x : E) :
    coverTwistedConvolutionEnd hK hπ hsmooth hcalc hh lam f x =
      coverRightConvolution hπ h (parameterTwist hK π f lam) x / hK.heightPower lam (π x) := rfl

/-- One finite equation on the covering valid for the whole parameter family, with
nonzero scalar coefficient at the specified base parameter. -/
def HasCoverConvolutionEquationAt (Kinf : Subgroup (InfiniteAdelicGroupPoints F G))
    {n : ℕ} (f : (Fin n → ℂ) → E → ℂ) (s₀ : Fin n → ℂ) : Prop :=
  ∃ (m : ℕ) (h : Fin m → E → ℂ) (b : Fin m → (Fin n → ℂ) → ℂ) (c : (Fin n → ℂ) → ℂ),
    (∀ i, IsCoverTestFunction π (h i) ∧ IsInfiniteSubgroupFinite π Kinf (h i) ∧
      IsInfiniteSubgroupFinite π Kinf (fun x => h i x⁻¹)) ∧
    (∀ i, Differentiable ℂ (b i)) ∧ Differentiable ℂ c ∧ c s₀ ≠ 0 ∧
    ∀ s x, ∑ i, b i s * coverRightConvolution hπ (h i) (f s) x = c s * f s x

/-- A fixed finite-dimensional space preserved by the transported convolutions yields
an entire convolution equation if the operator at the base parameter is injective. -/
def CoverConvolutionEquationFromFiniteModelStatement : Prop :=
  ∀ {n : ℕ} (e : (Fin n → ℂ) →ₗ[ℂ] ComplexCharacterParameter F P) (s₀ : Fin n → ℂ)
    (Kinf : Subgroup (InfiniteAdelicGroupPoints F G)) (h : E → ℂ) (hh : IsCoverTestFunction π h),
    IsInfiniteSubgroupFinite π Kinf h → IsInfiniteSubgroupFinite π Kinf (fun x => h x⁻¹) →
    ∀ (f : C(E, ℂ)) (S : Submodule ℂ C(E, ℂ)) [FiniteDimensional ℂ S], f ∈ S →
    ∀ (hS : ∀ s, ∀ v ∈ S, coverTwistedConvolutionEnd hK hπ hsmooth hcalc hh (e s) v ∈ S),
      Function.Injective ((coverTwistedConvolutionEnd hK hπ hsmooth hcalc hh (e s₀)).restrict (hS s₀)) →
      HasCoverConvolutionEquationAt hπ Kinf (fun s => parameterTwist hK π f (e s)) s₀

theorem coverConvolutionEquationAt_of_finiteModel :
    CoverConvolutionEquationFromFiniteModelStatement hK hπ hsmooth hcalc := by
  intro n e s₀ Kinf h hh hR hL f S _ hf hS hinj
  let embed : S →ₗ[ℂ] (E → ℂ) := (ContinuousMap.coeFnLinearMap ℂ).comp S.subtype
  have hembed : Function.Injective embed := by
    intro v w hvw
    apply S.injective_subtype
    ext x
    exact congrFun hvw x
  obtain ⟨nodes, coord, hcoord⟩ :=
    EisensteinJet.exists_evaluationEquiv (𝕜 := ℂ) (V := S) (X := E) embed hembed
  let m := Module.finrank ℂ S
  let twist (s : Fin n → ℂ) := coverContinuousParameterTwist hK hπ (e s)
  let L := coverRightConvolutionEnd hπ hsmooth hcalc hh
  let D (s : Fin n → ℂ) := (coverTwistedConvolutionEnd hK hπ hsmooth hcalc hh (e s)).restrict (hS s)
  let D' (s : Fin n → ℂ) := coord.toLinearMap.comp ((D s).comp coord.symm.toLinearMap)
  let B (s : Fin n → ℂ) : Matrix (Fin m) (Fin m) ℂ := (D' s).toMatrix'
  have hB (i j : Fin m) : Differentiable ℂ (fun s => B s i j) := by
    let v : S := coord.symm (Pi.single j 1)
    have hentry (s : Fin n → ℂ) : B s i j = (D s v : C(E, ℂ)) (nodes i) := by
      simp only [B, LinearMap.toMatrix'_apply, D', LinearMap.comp_apply, LinearEquiv.coe_coe]
      exact hcoord (D s v) i
    simp_rw [hentry]
    change Differentiable ℂ (fun s => coverTwistedConvolutionEnd hK hπ hsmooth hcalc hh
      (e s) (v : C(E, ℂ)) (nodes i))
    simp only [coverTwistedConvolutionEnd_apply, div_eq_mul_inv]
    exact (differentiable_coverRightConvolution_parameterTwist hK hπ e hh.1.1 hh.2.1
      (v : C(E, ℂ)).continuous (nodes i)).mul
      ((hK.differentiable_heightPower e (π (nodes i))).inv (fun s => hK.heightPower_ne_zero (e s) _))
  have hdet : (B s₀).det ≠ 0 := by
    rw [← LinearMap.det_toLin', ne_eq, LinearMap.det_eq_zero_iff_ker_ne_bot, not_not, LinearMap.ker_eq_bot]
    change Function.Injective ((D' s₀).toMatrix'.toLin')
    rw [Matrix.toLin'_toMatrix']
    exact coord.injective.comp (hinj.comp coord.symm.injective)
  let b (i : Fin m) (s : Fin n → ℂ) := (B s).charpoly.coeff (i.val + 1)
  let c (s : Fin n → ℂ) := -(B s).charpoly.coeff 0
  refine ⟨m, fun i => coverPositiveConvolutionPower hπ h i.val, b, c, fun i => ?_,
    fun i => differentiable_charpoly_coeff B hB _, (differentiable_charpoly_coeff B hB 0).neg, ?_, ?_⟩
  · exact ⟨(coverConvolutionPowers hπ hsmooth hcalc h hh _).1,
      isInfiniteSubgroupFinite_coverPositiveConvolutionPower hπ hsmooth hcalc Kinf hh hR hL _⟩
  · intro hzero
    apply hdet
    rw [Matrix.det_eq_sign_charpoly_coeff, neg_eq_zero.mp hzero, mul_zero]
  · intro s x
    let P := (B s).charpoly
    let V := Matrix.toLinAlgEquiv' (B s)
    let v : S := ⟨f, hf⟩
    have hcomm (w : S) : coord (D s w) = V (coord w) := by
      change _ = (B s).toLin' _
      rw [show (B s).toLin' = D' s from Matrix.toLin'_toMatrix' _]
      change coord (D s w) = coord (D s (coord.symm (coord w)))
      rw [coord.symm_apply_apply]
    have hV : Polynomial.aeval V P = 0 := by
      change Polynomial.aeval (Matrix.toLinAlgEquiv' (B s)) (B s).charpoly = 0
      rw [Polynomial.aeval_algHom_apply Matrix.toLinAlgEquiv', Matrix.aeval_self_charpoly, map_zero]
    have hmatrixPow (j : ℕ) (w : S) : coord ((D s ^ j) w) = (V ^ j) (coord w) := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ', Module.End.mul_apply, hcomm, ih, pow_succ', Module.End.mul_apply]
    have hzero : Polynomial.aeval (D s) P v = 0 := by
      apply coord.injective
      rw [show coord (0 : S) = 0 from coord.map_zero]
      have hmap : coord.toLinearMap (Polynomial.aeval (D s) P v) =
          Polynomial.aeval V P (coord v) := by
        simp only [Polynomial.aeval_eq_sum_range, LinearMap.sum_apply, LinearMap.smul_apply]
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul]
        exact congrArg (P.coeff j • ·) (hmatrixPow j v)
      change coord.toLinearMap (Polynomial.aeval (D s) P v) = 0
      rw [hmap, hV, LinearMap.zero_apply]
    have htwist (w : S) : twist s (D s w : C(E, ℂ)) = L (twist s (w : C(E, ℂ))) := by
      change twist s ((twist s).symm (L (twist s w))) = _
      exact (twist s).apply_symm_apply _
    have hkernelPow (j : ℕ) (w : S) :
        twist s (((D s) ^ j) w : S) = (L ^ j) (twist s w) := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ', Module.End.mul_apply, htwist, ih, pow_succ', Module.End.mul_apply]
    have hdeg : P.natDegree = m := by simp only [P, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    rw [Polynomial.aeval_eq_sum_range, hdeg, Finset.sum_range_succ'] at hzero
    simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      pow_zero, Module.End.one_apply] at hzero
    have hsum := Fin.sum_univ_eq_sum_range (fun j : ℕ => P.coeff (j + 1) • (D s ^ (j + 1)) v) m
    rw [← hsum] at hzero
    have hpoint := congrArg (fun w : S => twist s (w : C(E, ℂ)) x) hzero
    simp only [Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero,
      map_add, map_sum, map_smul, map_zero, ContinuousMap.coe_add, ContinuousMap.coe_sum,
      ContinuousMap.coe_smul, ContinuousMap.coe_zero, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
      Pi.zero_apply, hkernelPow, smul_eq_mul] at hpoint
    have hkernel (j : Fin m) :
        (L ^ (j.val + 1)) (twist s v) x = coverRightConvolution hπ (coverPositiveConvolutionPower hπ h j.val)
          (parameterTwist hK π f (e s)) x :=
      ((coverConvolutionPowers hπ hsmooth hcalc h hh j.val).2 (twist s f) x).symm
    simp only [hkernel] at hpoint
    rw [show twist s (v : C(E, ℂ)) x = parameterTwist hK π f (e s) x from rfl] at hpoint
    simpa only [P, c, b, neg_mul] using (eq_neg_of_add_eq_zero_left hpoint : _ = _)

end Langlands.Covering.CentralCover

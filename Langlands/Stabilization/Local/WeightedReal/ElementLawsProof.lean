import Langlands.Stabilization.Local.WeightedReal.ElementLaws
import Langlands.HarmonicAnalysis.HaarLine.Quotient
import Langlands.Endoscopy.SimultaneousTransfer.StableCovariance
import Langlands.LinearAlgebra.GMFamilySplittingDisplacement
import Langlands.Analysis.Local.QuotientMeasureEquiv
import Langlands.Analysis.Local.PeriodicQuotientAutomorphism

/-! # Transformation of real weighted integrals by passage to the limit -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure Filter
open Langlands.GroupScheme Langlands.Endoscopy Langlands.Analysis Langlands.GMFamily
open Langlands.QuotientIntegration Langlands.LinearAlgebra SimultaneousTransfer
open Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj Manifold ContDiff SimultaneousTransfer.PointInstances
  Transfer.Archimedean Topology NNReal

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

section

variable {G M : GroupScheme (Spec (CommRingCat.of ℝ))} {θ : G ≅ G} {τ : M ≅ M}
  {D : LeviChart θ τ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {a : Submodule ℝ E}

theorem regularApproach_neBot (R : Finset E) (a : Submodule ℝ E) :
    (regularApproach R a).NeBot := by
  classical
  exact mem_closure_iff_nhdsWithin_neBot.mp
    (dense_inner_ne_zero ((restrictedRoots a R).erase 0) (Finset.notMem_erase _ _) 0)

attribute [local instance] regularApproach_neBot

set_option maxHeartbeats 800000 in
/-- The moving determinant after taking semisimple parts is still invariant
under twisted conjugation, including at nonsemisimple points. -/
theorem realDiscriminantRoot_conj [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (θ : G ≅ G) (x p : rationalPoints G) :
    realDiscriminantRoot θ ((rationalTwist θ).conj x p) = realDiscriminantRoot θ p := by
  let e := Lie.targetEquiv (G.innerIso x) ℝ
  have h : (adjointDifferential θ p).comp e.toLinearMap =
      e.toLinearMap.comp (adjointDifferential θ ((rationalTwist θ).conj x p)) := by
    apply LinearMap.ext
    intro v
    apply Additive.toMul.injective
    apply Subtype.ext
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, e, Lie.targetEquiv_apply,
      adjointDifferential, lieKernelTargetLinear_val, Category.assoc, ← Grp.comp_hom_hom,
      adjointAt_conj]
  unfold realDiscriminantRoot
  have hh := jordanSemisimplePart_intertwines e.toLinearMap h
  have hd := movingDet_congr
    (jordanSemisimplePart (adjointDifferential θ ((rationalTwist θ).conj x p)))
    (jordanSemisimplePart (adjointDifferential θ p)) e (fun v => DFunLike.congr_fun hh.symm v)
  rw [hd]

private lemma haarRatio_map {A B : Type*} [Group A] [Group B]
    [TopologicalSpace A] [IsTopologicalGroup A] [MeasurableSpace A] [BorelSpace A]
    [LocallyCompactSpace A] [SecondCountableTopology A]
    [TopologicalSpace B] [IsTopologicalGroup B] [MeasurableSpace B] [BorelSpace B]
    [LocallyCompactSpace B] (e : A ≃ₜ* B) (ma mb : Measure A) [ma.IsHaarMeasure] [mb.IsHaarMeasure]
    (u v : Measure B) [u.IsHaarMeasure] [v.IsHaarMeasure]
    (hu : u = ma.map e) (hv : v = mb.map e) :
    haarScalarFactor u v = haarScalarFactor ma mb := by
  have he : u = haarScalarFactor ma mb • v := by
    rw [hu, hv]
    conv_lhs => rw [isMulLeftInvariant_eq_smul ma mb]
    rw [Measure.map_smul]
    exact e.continuous.measurable.aemeasurable
  simp only [he, haarScalarFactor_smul, haarScalarFactor_self, smul_eq_mul, mul_one]

local instance realLC {A : GroupScheme (Spec (CommRingCat.of ℝ))} [IsAffine A.X.left]
    [LocallyOfFiniteType A.X.hom] : LocallyCompactSpace (rationalPoints A) :=
  rationalPoint_locallyCompactSpace ℝ A

variable [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine M.X.left]
  [IsAffineHom G.X.hom] [MeasurableSpace E] [BorelSpace E]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [ChartedSpace V (rationalPoints G)]
  {X : RealJData D R a} {w : rationalPoints G →* ℂˣ}

namespace RealJData

private theorem linear (hc : ModifiedConvergence V X w)
    (p : rationalPoints M) (dg : Measure (rationalPoints G)) (dh : Measure (X.neutral p))
    [dg.IsHaarMeasure] [dh.IsHaarMeasure] : IsLinearMap ℂ (weightedJ (V := V) X w p dg dh) := by
  constructor
  · intro f g
    refine tendsto_nhds_unique (hc p dg dh (f + g)).2
      (((hc p dg dh f).2.add (hc p dg dh g).2).congr' ?_)
    filter_upwards [(hc p dg dh f).1, (hc p dg dh g).1] with H hf hg
    simp only [mwSum, perturbationSum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun L _ => ?_
    have hd : X.density w p (f + g).val H L = X.density w p f.val H L +
        X.density w p g.val H L := by
      funext q
      induction q using Quotient.inductionOn with
      | h y =>
        simp only [density, Pi.add_apply, weightedOrbit]
        split
        · simp only [descend_mk]
          rw [show (f + g).val = f.val + g.val from rfl, Pi.add_apply, mul_add, add_mul]
        · simp
    rw [← mul_add, perturbedJ, perturbedJ, perturbedJ, hd]
    simp only [Pi.add_apply, integral_add (hf L) (hg L), mul_add]
  · intro c f
    rw [smul_eq_mul]
    refine tendsto_nhds_unique (hc p dg dh (c • f)).2
      (((hc p dg dh f).2.const_mul c).congr' ?_)
    refine Eventually.of_forall fun H => ?_
    simp only [mwSum, perturbationSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun L _ => ?_
    have hd : X.density w p (c • f).val H L = fun q => c * X.density w p f.val H L q := by
      funext q
      induction q using Quotient.inductionOn with
      | h y =>
        simp only [density, weightedOrbit]
        split
        · simp only [descend_mk, show (c • f).val = c • f.val from rfl, Pi.smul_apply, smul_eq_mul]
          ring
        · simp
    rw [perturbedJ, perturbedJ, hd, integral_const_mul]
    ring

variable [LocallyOfFiniteType M.X.hom]

private theorem haar_change (hc : ModifiedConvergence V X w)
    (p : rationalPoints M) (dg dg' : Measure (rationalPoints G)) (dh dh' : Measure (X.neutral p))
    [dg.IsHaarMeasure] [dg'.IsHaarMeasure] [dh.IsHaarMeasure] [dh'.IsHaarMeasure]
    (f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G)) :
    weightedJ X w p dg' dh' f = ((haarScalarFactor dg' dg : ℂ) / haarScalarFactor dh' dh) *
      weightedJ X w p dg dh f := by
  let m := (X.measures p).orbit dg dh
  let m' := (X.measures p).orbit dg' dh'
  let : LocallyCompactSpace (X.neutral p) := (X.measures p).closed.locallyCompactSpace
  let : LocallyCompactSpace (D.stabilizer (X.C p)) := m.closed.locallyCompactSpace
  let : SecondCountableTopology (X.neutral p) :=
    TopologicalSpace.secondCountableTopology_induced _ (rationalPoints M) Subtype.val
  have hr : haarScalarFactor m'.dh m.dh = haarScalarFactor dh' dh := by
    exact haarRatio_map (X.measures p).e dh' dh m'.dh m.dh
      ((X.measures p).transport dg' dh') ((X.measures p).transport dg dh)
  refine tendsto_nhds_unique (hc p dg' dh' f).2 (((hc p dg dh f).2.const_mul _).congr' ?_)
  refine Eventually.of_forall fun H => ?_
  simp only [mwSum, perturbationSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun L _ => ?_
  have hi := m.compat.integral_haar_change m.closed m'.compat (X.density w p f.val H L)
  rw [hr] at hi
  rw [perturbedJ, perturbedJ, hi]
  ring

private theorem ker_conj {A : Type*} [Group A] (w : A →* ℂˣ)
    {S T : Subgroup A} (r : A) (e : S ≃* T) (he : ∀ z, (e z).val = r * z.val * r⁻¹) :
    T ≤ w.ker ↔ S ≤ w.ker := by
  have hw (z : S) : w (e z).val = w z.val := by
    rw [he, map_mul, map_mul, map_inv, mul_comm (w r), mul_inv_cancel_right]
  constructor
  · intro h x hx
    exact (hw ⟨x, hx⟩).symm.trans (h (e ⟨x, hx⟩).property)
  · intro h x hx
    obtain ⟨z, hz⟩ := e.surjective ⟨x, hx⟩
    have ht := hw z
    rw [hz] at ht
    exact ht.trans (h z.property)

set_option maxHeartbeats 1000000 in
omit [IsAffineHom G.X.hom] [LocallyOfFiniteType M.X.hom] in
private theorem density_conj (p q y : rationalPoints M)
    (hy : (rationalTwist τ).conj y p = q)
    (hk : D.stabilizer (X.C q) ≤ w.ker ↔ D.stabilizer (X.C p) ≤ w.ker)
    (f : rationalPoints G → ℂ) (H : a) (L : leviSpaces R a) (g : rationalPoints G) :
    X.density w q f H L (Quotient.mk _ ((rationalPoints.map D.j y)⁻¹ * g)) =
      (((w (rationalPoints.map D.j y))⁻¹ : ℂˣ) : ℂ) *
        X.density w p f H L (Quotient.mk _ g) := by
  have hq : D.point (X.exp H * q) =
      (rationalTwist θ).conj (rationalPoints.map D.j y) (D.point (X.exp H * p)) := by
    rw [← D.point_conj, X.conj_exp_mul, hy]
  unfold density weightedOrbit
  by_cases h : D.stabilizer (X.C p) ≤ w.ker
  · rw [dite_eq_left (hk.mpr h), dite_eq_left h]
    let r := rationalPoints.map D.j y
    change (w (r⁻¹ * g) : ℂ) * f ((rationalTwist θ).conj (r⁻¹ * g) (D.point (X.exp H * q))) *
        (X.weight L (r⁻¹ * g) : ℂ) =
      _ * ((w g : ℂ) * f ((rationalTwist θ).conj g (D.point (X.exp H * p))) * (X.weight L g : ℂ))
    have hv : X.weight L (r⁻¹ * g) = X.weight L g := by
      simpa only [map_inv] using X.weight_mul L y⁻¹ g
    rw [hv, hq, ← TwistedSpace.conj_mul, show rationalPoints.map D.j y = r from rfl,
      mul_inv_cancel_left, map_mul, map_inv, Units.val_mul]
    simp only [mul_assoc]
  · simp only [dite_eq_right (mt hk.mp h), dite_eq_right h, Pi.zero_apply, zero_mul, mul_zero]

set_option maxHeartbeats 1200000 in
omit [LocallyOfFiniteType M.X.hom] in
private theorem conjugate (hc : ModifiedConvergence V X w)
    (p q y : rationalPoints M) (hy : (rationalTwist τ).conj y p = q)
    (hr : (X.correction q).modified = (X.correction p).modified)
    (e : X.neutral p ≃ₜ* X.neutral q)
    (he : ∀ z, (e z).val = y⁻¹ * z.val * y)
    (dg : Measure (rationalPoints G)) (dh : Measure (X.neutral p)) (dh' : Measure (X.neutral q))
    [dg.IsHaarMeasure] [dh.IsHaarMeasure] [dh'.IsHaarMeasure] (hm : MeasurePreserving e dh dh')
    (f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G)) :
    weightedJ X w q dg dh' f =
      (((w (rationalPoints.map D.j y))⁻¹ : ℂˣ) : ℂ) * weightedJ X w p dg dh f := by
  let m := (X.measures p).orbit dg dh
  let m' := (X.measures q).orbit dg dh'
  let r := rationalPoints.map D.j y
  let j := (X.measures p).e.symm.trans (e.trans (X.measures q).e)
  have hj (z : D.stabilizer (X.C p)) : (j z).val = r⁻¹ * z.val * (r⁻¹)⁻¹ := by
    obtain ⟨u, rfl⟩ := (X.measures p).e.surjective z
    change ((X.measures q).e (e ((X.measures p).e.symm ((X.measures p).e u)))).val = _
    rw [ContinuousMulEquiv.symm_apply_apply, (X.measures q).incl, he, map_mul, map_mul,
      map_inv, (X.measures p).incl, inv_inv]
  have hjm : MeasurePreserving j m.dh m'.dh := by
    refine ⟨j.continuous.measurable, ?_⟩
    rw [(X.measures p).transport dg dh, (X.measures q).transport dg dh',
      Measure.map_map (show Measurable j from j.continuous.measurable)
        (show Measurable (X.measures p).e from (X.measures p).e.continuous.measurable),
      ← hm.map_eq, Measure.map_map
        (show Measurable (X.measures q).e from (X.measures q).e.continuous.measurable)
        hm.measurable]
    congr 1
    funext z
    exact congrArg (fun s => (X.measures q).e (e s)) ((X.measures p).e.symm_apply_apply z)
  obtain ⟨u, hu, _, hp⟩ := conjugateMeasure _ _ _ m'.closed r⁻¹ j hj dg _ _ hjm m.ν m.compat
  have hk := ker_conj w r⁻¹ j.toMulEquiv hj
  refine tendsto_nhds_unique (hc q dg dh' f).2 (((hc p dg dh f).2.const_mul _).congr' ?_)
  refine Eventually.of_forall fun H => ?_
  have hd : realDiscriminantRoot θ (D.point (X.exp H * q)) =
      realDiscriminantRoot θ (D.point (X.exp H * p)) := by
    rw [← hy, ← X.conj_exp_mul, D.point_conj, realDiscriminantRoot_conj]
  simp only [mwSum, perturbationSum, RealCorrection.mwFamily, hr, Finset.mul_sum]
  refine Finset.sum_congr rfl fun L _ => ?_
  have hρ (z : LeftQuotient (D.stabilizer (X.C p))) :
      X.density w q f.val H L (u z) = (((w r)⁻¹ : ℂˣ) : ℂ) * X.density w p f.val H L z := by
    induction z using Quotient.inductionOn with
    | h g =>
      rw [hu]
      exact density_conj p q y hy hk f.val H L g
  have hi : (∫ z, X.density w q f.val H L z ∂m'.ν) =
      (((w r)⁻¹ : ℂˣ) : ℂ) * ∫ z, X.density w p f.val H L z ∂m.ν := by
    refine (MeasurePreserving.integral_comp' (f := u.toMeasurableEquiv)
      (hp _ m'.compat) (X.density w q f.val H L)).symm.trans ?_
    change (∫ z, X.density w q f.val H L (u z) ∂m.ν) = _
    simp_rw [hρ]
    exact integral_const_mul _ _
  rw [perturbedJ, perturbedJ, hd, hi]
  dsimp only [r]
  ring

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType M.X.hom] [MeasurableSpace E] [BorelSpace E] in
private theorem normalizes_and_pow (X : RealJData D R a) (p y : rationalPoints M)
    (hy : y ∈ (rationalTwist τ).centralizer p) :
    y ∈ Subgroup.normalizer (X.neutral p : Set (rationalPoints M)) ∧
      ∃ n : ℕ, n ≠ 0 ∧ y ^ n ∈ X.neutral p := by
  let Z := (X.C p).Z
  let i := (X.C p).i
  have hn : X.neutral p = (IdentityComponent.rationalIdentitySubgroup Z).map
      (rationalPoints.map i) := by
    have hi : rationalPoints.map (identityComponentι Z ≫ i) =
        (rationalPoints.map i).comp (rationalPoints.map (identityComponentι Z)) := by
      apply MonoidHom.ext
      intro z
      exact (Category.assoc z (identityComponentι Z).hom.hom i.hom.hom).symm
    change neutralPoints i = _
    rw [neutralPoints, hi, MonoidHom.range_comp]
    rfl
  rw [← (schemeCentralizer M τ p Z i (X.C p).represents).1] at hy
  obtain ⟨z, rfl⟩ := hy
  rw [hn]
  constructor
  · apply Subgroup.le_normalizer_map
    refine ⟨z, ?_, rfl⟩
    have : (IdentityComponent.rationalIdentitySubgroup Z : Subgroup (rationalPoints Z)).Normal :=
      IdentityComponent.normal_rationalIdentitySubgroup Z
    rw [Subgroup.normalizer_eq_top]
    exact Subgroup.mem_top _
  · let t := IdentityComponent.rationalComponentProjection Z
    refine ⟨orderOf (t z), (orderOf_pos _).ne', z ^ orderOf (t z), ?_, map_pow _ _ _⟩
    rw [← IdentityComponent.ker_rationalComponentProjection]
    exact (map_pow t z (orderOf (t z))).trans (pow_orderOf_eq_one _)

private theorem inner_equiv {A : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    (S : Subgroup A) (y : A) (hy : y ∈ Subgroup.normalizer (S : Set A)) :
    ∃ e : S ≃ₜ* S, ∀ z, (e z).val = y⁻¹ * z.val * y := by
  let j : A ≃ₜ* A :=
    { toMulEquiv := MulAut.conj y⁻¹
      continuous_toFun := by
        change Continuous (fun x : A => y⁻¹ * x * (y⁻¹)⁻¹)
        fun_prop
      continuous_invFun := by
        change Continuous (fun x : A => (y⁻¹)⁻¹ * x * y⁻¹)
        fun_prop }
  have hj (x : A) : j x = y⁻¹ * x * y := by
    change y⁻¹ * x * (y⁻¹)⁻¹ = _
    rw [inv_inv]
  refine ⟨subgroupContinuousMulEquiv j S S (fun x => ?_), fun z => hj z.val⟩
  rw [hj]
  exact (Subgroup.mem_normalizer_iff''.mp hy x).symm

private theorem character_eq_one (c : ℝ≥0) (z : ℂˣ) (n : ℕ) (hn : n ≠ 0)
    (hz : z ^ n = 1) (h : ((z⁻¹ : ℂˣ) : ℂ) = 1 / (c : ℂ)) : z = 1 := by
  have hpow : ((z⁻¹ : ℂˣ) : ℂ) ^ n = 1 := by
    rw [← Units.val_pow_eq_pow_val, inv_pow, hz, inv_one, Units.val_one]
  have he : (1 / (c : ℝ)) ^ n = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_one]
    rw [h] at hpow
    exact hpow
  have h1 := (pow_eq_one_iff_of_nonneg (by positivity) hn).mp he
  apply inv_eq_one.mp
  apply Units.ext
  rw [h, Units.val_one]
  simpa using congrArg Complex.ofReal h1

set_option maxHeartbeats 1000000 in
private theorem cancel (hc : ModifiedConvergence V X w)
    (p : rationalPoints M) (dg : Measure (rationalPoints G)) (dh : Measure (X.neutral p))
    [dg.IsHaarMeasure] [dh.IsHaarMeasure]
    (hw : ¬ (rationalTwist τ).centralizer p ≤ (w.comp (rationalPoints.map D.j)).ker)
    (f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G)) :
    weightedJ X w p dg dh f = 0 := by
  by_cases hk : D.stabilizer (X.C p) ≤ w.ker
  · by_contra hJ
    apply hw
    intro y hy
    obtain ⟨hnorm, n, hn, hyN⟩ := X.normalizes_and_pow p y hy
    obtain ⟨e, he⟩ := inner_equiv (X.neutral p) y hnorm
    have hm : MeasurePreserving e dh (dh.map e) := ⟨e.continuous.measurable, rfl⟩
    have h := conjugate hc p p y hy rfl e he dg dh (dh.map e) hm f
    rw [haar_change hc p dg dg dh (dh.map e) f, haarScalarFactor_self] at h
    apply character_eq_one (haarScalarFactor (dh.map e) dh) _ n hn
    · rw [← map_pow]
      exact hk ⟨y ^ n, hyN, rfl⟩
    · simpa only [MonoidHom.comp_apply, NNReal.coe_one, Complex.ofReal_one] using
        (mul_right_cancel₀ hJ h.symm)
  · refine tendsto_nhds_unique (hc p dg dh f).2 (tendsto_const_nhds.congr' ?_)
    refine Eventually.of_forall fun H => ?_
    simp [mwSum, perturbationSum, perturbedJ, density, weightedOrbit, hk]

end RealJData

end

theorem elementLaws {G M : GroupScheme (Spec (CommRingCat.of ℝ))} {θ : G ≅ G} {τ : M ≅ M}
    {D : LeviChart θ τ} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine M.X.left]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Finset E} {a : Submodule ℝ E} (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [ChartedSpace V (rationalPoints G)] [IsAffineHom G.X.hom] [LocallyOfFiniteType M.X.hom]
    [MeasurableSpace E] [BorelSpace E] (X : RealJData D R a) (w : rationalPoints G →* ℂˣ) :
    ElementLawsStatement V X w := by
  intro hc hr
  exact ⟨RealJData.linear hc, RealJData.haar_change hc,
    fun p y => RealJData.conjugate hc p _ y rfl (hr p y), RealJData.cancel hc⟩

end Langlands.Stabilization.Local.WeightedReal

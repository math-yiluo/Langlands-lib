import Langlands.Algebra.BilinearCovectorPairing
import Langlands.Representation.Archimedean.HarishChandraCasimirEnergy
import Langlands.Representation.Archimedean.HarishChandraExponentialSliceCovector

noncomputable section

open Filter Function Set
open scoped ContDiff Interval Manifold Topology

namespace Langlands.Archimedean

open Langlands.Algebra Langlands.Analysis Langlands.Geometry.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [Group G] [ChartedSpace H G] [LieGroup I ∞ G]
  [I.Boundaryless] [T2Space G]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

local notation "𝔤" => GroupLieAlgebra I G
local notation "Test" => ManifoldTestFunction I G

private theorem mfderiv_inv_one_eq_neg_id :
    (mfderiv I I (Inv.inv : G → G) 1 : E →L[ℝ] E) = -ContinuousLinearMap.id ℝ E := by
  let e := boundarylessExponential (G := G) I
  let N : E →L[ℝ] E := -ContinuousLinearMap.id ℝ E
  have he := hasMFDerivAt_boundarylessExponential_zero (G := G) I
  have h₀ : e 0 = 1 := boundarylessExponential_zero I
  have hneg : Inv.inv ∘ e = e ∘ N := by
    funext X
    change (boundarylessExponential (G := G) I X)⁻¹ = boundarylessExponential I (-X)
    rw [← neg_one_smul ℝ X, boundarylessExponential_smul_eq_time I X (-1)]
    change ((boundarylessOneParameterSubgroup (I := I) X) _)⁻¹ =
      (boundarylessOneParameterSubgroup (I := I) X) _
    rw [← map_inv]
    rfl
  have hi : MDifferentiableAt I I (Inv.inv : G → G) (e 0) :=
    (contMDiff_inv I ∞).mdifferentiableAt (by simp)
  have h₁ := (hi.hasMFDerivAt.comp 0 he).mfderiv
  have he' : HasMFDerivAt 𝓘(ℝ, E) I e (N 0) (ContinuousLinearMap.id ℝ E) := by
    rwa [map_zero]
  have h₂ := (he'.comp 0 N.hasFDerivAt.hasMFDerivAt).mfderiv
  rw [hneg, h₂] at h₁
  apply ContinuousLinearMap.ext
  intro X
  have h := DFunLike.congr_fun h₁ X
  change -X = (mfderiv I I (Inv.inv : G → G) (e 0) : E →L[ℝ] E) X at h
  rw [h₀] at h
  exact h.symm

/-- In right-translated coordinates the left regular directional value
    pairs the differential with the negative of the infinitesimal generator. -/
theorem leftRegularDirectionalValue_eq_neg_rightTranslatedDifferential (X : 𝔤)
    {f : G → ℂ} {b : G} (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f b) :
    leftRegularDirectionalValue I X f b = -rightTranslatedDifferential I f b X := by
  let q (u : G) := f (u * b)
  have hq : MDifferentiableAt I 𝓘(ℝ, ℂ) q 1 := by
    have hf' : MDifferentiableAt I 𝓘(ℝ, ℂ) f ((1 : G) * b) := by rwa [one_mul]
    exact hf'.comp 1 mdifferentiableAt_mul_right
  have hq' : MDifferentiableAt I 𝓘(ℝ, ℂ) q ((1 : G)⁻¹) := by rwa [inv_one]
  have hi := (contMDiff_inv (G := G) I ∞).mdifferentiableAt (x := (1 : G)) (by simp)
  have h := mfderiv_comp 1 hq' hi
  rw [inv_one, mfderiv_inv_one_eq_neg_id I] at h
  rw [leftRegularDirectionalValue_eq]
  change mfderiv I 𝓘(ℝ, ℂ) (q ∘ Inv.inv) 1 X = -mfderiv I 𝓘(ℝ, ℂ) q 1 X
  rw [h]
  change (mfderiv I 𝓘(ℝ, ℂ) q 1 : E →L[ℝ] ℂ) (-X) = -mfderiv I 𝓘(ℝ, ℂ) q 1 X
  exact map_neg _ _

/-- The weak Casimir pairing in right-translated tangent coordinates. -/
theorem leftCasimirEnergy_eq_inverseFormCovectorPairing (hclass : IsHarishChandraClass (G := G) I)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ 𝔤) (f g : Test) (x : G) :
    leftCasimirEnergy I hclass b f g x =
      inverseFormCovectorPairing (harishChandraInvariantForm I hclass)
        (harishChandraInvariantForm_nondegenerate I hclass)
        (rightTranslatedDifferential I f x).toLinearMap (rightTranslatedDifferential I g x).toLinearMap := by
  let l : 𝔤 →ₗ[ℝ] ℂ := (rightTranslatedDifferential I f x).toLinearMap
  let m : 𝔤 →ₗ[ℝ] ℂ := (rightTranslatedDifferential I g x).toLinearMap
  refine Eq.trans ?_ (inverseFormCovectorPairing_eq_sum _
    (harishChandraInvariantForm_nondegenerate I hclass) (harishChandraInvariantForm_isSymm I hclass) l m b).symm
  unfold leftCasimirEnergy
  apply Finset.sum_congr rfl
  intro i _
  rw [leftRegularDirectionalValue_eq_neg_rightTranslatedDifferential I _
      (f.contMDiff.mdifferentiable (by simp) x),
    leftRegularDirectionalValue_eq_neg_rightTranslatedDifferential I _
      (g.contMDiff.mdifferentiable (by simp) x)]
  exact neg_mul_neg _ _

private abbrev fixedLieModule (a : G) : Submodule ℝ E := (realAdjointFixedSubalgebra I a).toSubmodule
local notation "Fixed(" a ")" => fixedLieModule I a
local notation "Orbit(" a ")" => LinearMap.range (conjugationDifference I a)
local notation "Params(" a ")" => Orbit(a) × Fixed(a)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space G] in
/-- The chain rule in right-translated tangent coordinates. -/
theorem mfderiv_comp_rightTranslatedDifferential_eq {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : G → ℂ} {g : F → G} {p : F}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f (g p)) (hg : MDifferentiableAt 𝓘(ℝ, F) I g p) :
    (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℂ) (f ∘ g) p : F →L[ℝ] ℂ) =
      (rightTranslatedDifferential I f (g p)).comp (rightCoordinateDerivative I g p) := by
  let R (q : F) := g q * (g p)⁻¹
  let h (z : G) := f (z * g p)
  have hR : MDifferentiableAt 𝓘(ℝ, F) I R p :=
    (mdifferentiableAt_mul_right (I := I)).comp p hg
  have hR₀ : R p = 1 := mul_inv_cancel _
  have hh : MDifferentiableAt I 𝓘(ℝ, ℂ) h (R p) := by
    rw [hR₀]
    have hf' : MDifferentiableAt I 𝓘(ℝ, ℂ) f ((1 : G) * g p) := by rwa [one_mul]
    exact hf'.comp 1 mdifferentiableAt_mul_right
  have heq : h ∘ R = f ∘ g := by
    funext q
    simp [h, R, mul_assoc]
  have hchain := mfderiv_comp p hh hR
  rw [hR₀, heq] at hchain
  exact hchain

/-- The translated exponential pulls back any covector through the
    restricted differential of the exponential. -/
theorem mfderiv_translatedCentralizerExponential (a : G) (Y : Fixed(a)) {f : G → ℂ}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f (translatedCentralizerExponential I a Y)) :
    (mfderiv 𝓘(ℝ, Fixed(a)) 𝓘(ℝ, ℂ) (fun z : Fixed(a) =>
      f (translatedCentralizerExponential I a z)) Y : Fixed(a) →L[ℝ] ℂ) =
      (rightTranslatedDifferential I f (translatedCentralizerExponential I a Y)).comp
        ((Fixed(a)).subtypeL.comp (fixedExponentialDerivative I a Y)) := by
  let g := fixedExponentialConjugationSlice I a
  let J := ContinuousLinearMap.inr ℝ Orbit(a) Fixed(a)
  have hJ (z : Fixed(a)) : g (J z) = translatedCentralizerExponential I a z := by
    change boundarylessExponential (G := G) I 0 * translatedCentralizerExponential I a z *
      (boundarylessExponential (G := G) I 0)⁻¹ = _
    simp
  have hf' : MDifferentiableAt I 𝓘(ℝ, ℂ) f (g (J Y)) := by rwa [hJ]
  have hg := (contMDiff_fixedExponentialConjugationSlice I a).mdifferentiable (by simp) (J Y)
  have hfg := mfderiv_comp_rightTranslatedDifferential_eq I hf' hg
  have hcomp := ((hf'.comp (J Y) hg).hasMFDerivAt.comp Y J.hasFDerivAt.hasMFDerivAt).mfderiv
  rw [hfg] at hcomp
  change (mfderiv 𝓘(ℝ, Fixed(a)) 𝓘(ℝ, ℂ) ((f ∘ g) ∘ J) Y : Fixed(a) →L[ℝ] ℂ) =
    (rightTranslatedDifferential I f (g (J Y))).comp
      ((rightCoordinateDerivative I g (J Y)).comp J) at hcomp
  rw [hJ] at hcomp
  have heq : (fun z : Fixed(a) => f (translatedCentralizerExponential I a z)) = (f ∘ g) ∘ J :=
    funext fun z => congrArg f (hJ z).symm
  rw [heq, hcomp]
  apply ContinuousLinearMap.ext
  intro w
  change rightTranslatedDifferential I f _ (rightCoordinateDerivative I g (0, Y) (0, w)) =
    rightTranslatedDifferential I f _ (fixedExponentialDerivative I a Y w : E)
  rw [rightCoordinateDerivative_fixedExponentialConjugationSlice_zero_fst I a Y]
  simp

/-- The transverse derivative stays invertible on a neighborhood of the
    center of the split slice. -/
theorem eventually_det_exponentialSliceOrbitDerivative_ne_zero (a : G)
    (ha : IsCompl Orbit(a) (LinearMap.ker (conjugationDifference I a))) :
    ∀ᶠ Y : Fixed(a) in 𝓝 0, (exponentialSliceOrbitDerivative I a Y).det ≠ 0 := by
  obtain ⟨e, h₀, he⟩ := isLocalDiffeomorphAt_fixedExponentialConjugationSlice I a ha
  let L := fixedExponentialSliceBlockEquiv I a ha
  have hloc := isLocalDiffeomorphOn_of_eqOn_openPartialHomeomorph I e.toOpenPartialHomeomorph
    e.contMDiffOn_toFun e.contMDiffOn_invFun he
  have hmap : Continuous (fun Y : Fixed(a) => ((0 : Orbit(a)), Y)) :=
    continuous_const.prodMk continuous_id
  filter_upwards [hmap.continuousAt.eventually (e.open_source.mem_nhds h₀)] with Y hY
  have hpos : 0 < fixedExponentialSliceDensity I a L (0, Y) :=
    rightCoordinateDensity_pos I L (hloc ⟨(0, Y), hY⟩)
  rw [fixedExponentialSliceDensity_zero_fst I a ha] at hpos
  intro h
  rw [h, abs_zero, zero_mul] at hpos
  exact lt_irrefl _ hpos

omit [I.Boundaryless] [T2Space G] in
private theorem isCompl_fixed_orbit (a : G)
    (ha : IsCompl Orbit(a) (LinearMap.ker (conjugationDifference I a))) :
    IsCompl Fixed(a) Orbit(a) := by
  let A : E →L[ℝ] E := groupTangentConjugation I a
  have hD : A.toLinearMap - 1 = conjugationDifference I a⁻¹ := by
    unfold conjugationDifference
    rw [inv_inv]
    rfl
  have hk : Fixed(a) = LinearMap.ker (conjugationDifference I a) := calc
    Fixed(a) = LinearMap.ker (A.toLinearMap - (1 : E →ₗ[ℝ] E)) := rfl
    _ = LinearMap.ker (conjugationDifference I a⁻¹) := congrArg LinearMap.ker hD
    _ = LinearMap.ker (conjugationDifference I a) := ker_conjugationDifference_inv I a
  exact hk.symm ▸ ha.symm

private theorem expDifferenceFactor_apply_of_apply_eq_zero {T : E →L[ℝ] E} {v : E}
    (hv : T v = 0) : expDifferenceFactor T v = v := by
  let C := ContinuousLinearMap.apply ℝ E v
  let u (t : ℝ) := NormedSpace.exp (t • T)
  have hEq : (fun t => C (u t)) = fun _ => v := by
    funext t
    have h := congrArg (fun A : E →L[ℝ] E => A v)
      (exp_sub_one_eq_expDifferenceFactor_mul (t • T))
    change u t v - v = expDifferenceFactor (t • T) (t • T v) at h
    rw [hv, smul_zero, map_zero] at h
    exact sub_eq_zero.mp h
  have hu : Continuous u := by
    have hexp : Continuous (NormedSpace.exp : (E →L[ℝ] E) → E →L[ℝ] E) :=
      continuous_iff_continuousAt.mpr fun A => (NormedSpace.exp_analytic (𝕂 := ℝ) A).continuousAt
    exact hexp.comp (continuous_id.smul continuous_const)
  change C (∫ t in (0 : ℝ)..1, u t) = v
  rw [← C.intervalIntegral_comp_comm (hu.intervalIntegrable _ _), hEq,
    intervalIntegral.integral_const, sub_zero, one_smul]

set_option maxHeartbeats 1000000 in
/-- At an invariant first covector, the ambient inverse-form pairing
    restricts to the fixed space along the translated exponential. -/
theorem eventually_inverseFormCovectorPairing_translatedCentralizerExponential
    (hclass : IsHarishChandraClass (G := G) I) (a : G)
    (ha : IsCompl Orbit(a) (LinearMap.ker (conjugationDifference I a))) :
    ∀ᶠ Y : Fixed(a) in 𝓝 0, ∀ {l : 𝔤 →ₗ[ℝ] ℂ} (m : 𝔤 →ₗ[ℝ] ℂ),
      l.comp (groupTangentConjugationLieEquiv I (translatedCentralizerExponential I a Y)).toLinearMap = l →
      inverseFormCovectorPairing (harishChandraInvariantForm I hclass)
        (harishChandraInvariantForm_nondegenerate I hclass) l m =
      inverseFormCovectorPairing (harishChandraFixedInvariantForm I hclass a)
        (harishChandraFixedInvariantForm_nondegenerate I hclass a ha)
        (l.comp (Fixed(a)).subtype)
        (m.comp ((Fixed(a)).subtype.comp (fixedExponentialDerivative I a Y).toLinearMap)) := by
  let T : Fixed(a) →L[ℝ] (E →L[ℝ] E) :=
    (continuousLieAdjoint (G := G) I).comp (Fixed(a)).subtypeL
  have hT : Tendsto T (𝓝 0) (𝓝 0) := by
    have h := T.continuous.continuousAt (x := 0)
    rw [ContinuousAt, map_zero] at h
    exact h
  filter_upwards [eventually_det_exponentialSliceOrbitDerivative_ne_zero I a ha,
    hT.eventually eventually_isUnit_expDifferenceFactor] with Y hdet hunit
  intro l m hl
  let B := harishChandraInvariantForm I hclass
  let hB := harishChandraInvariantForm_nondegenerate I hclass
  let b := translatedCentralizerExponential I a Y
  let e := (groupTangentConjugationLieEquiv I b).toLinearEquiv
  let A : E →L[ℝ] E := groupTangentConjugation I a
  have hOrb : Surjective (exponentialSliceOrbitDerivative I a Y) := by
    have hker : LinearMap.ker (exponentialSliceOrbitDerivative I a Y).toLinearMap = ⊥ :=
      not_ne_iff.mp fun hk => hdet (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hk)
    exact LinearMap.surjective_of_injective (LinearMap.ker_eq_bot.mp hker)
  have hLOrb (w : Orbit(a)) : l w.val = 0 := by
    obtain ⟨v, rfl⟩ := hOrb w
    let v₀ : 𝔤 := v.val
    have h : l (e v₀) = l v₀ := DFunLike.congr_fun hl v₀
    change l (v₀ - e v₀) = 0
    rw [map_sub, h, sub_self]
  have hpres (c : ℂ →ₗ[ℝ] ℝ) :
      let r := covectorRepresenter (harishChandraFixedInvariantForm I hclass a)
        (harishChandraFixedInvariantForm_nondegenerate I hclass a ha) c (l.comp (Fixed(a)).subtype)
      covectorRepresenter B hB c l = (fixedExponentialDerivative I a Y r : E) := by
    intro r
    let w : E := r.val
    have hr : covectorRepresenter B hB c l = r.val :=
      covectorRepresenter_eq_subtype_of_annihilates B hB (isCompl_fixed_orbit I a ha)
        (fun p q => harishChandraInvariantForm_fixed_orbit I hclass a p q.property)
        (harishChandraFixedInvariantForm_nondegenerate I hclass a ha) c l hLOrb
    have hfix := covectorRepresenter_comp_equiv B hB e
      (harishChandraInvariantForm_apply_adjoint I hclass b) c l
    change covectorRepresenter B hB c (l.comp e.toLinearMap) =
      e.symm (covectorRepresenter B hB c l) at hfix
    change l.comp e.toLinearMap = l at hl
    rw [hl, hr] at hfix
    have hbr : e r.val = r.val := (congrArg e hfix).trans (e.apply_symm_apply _)
    have har : A w = w := by
      have h := r.property
      change A w - w = 0 at h
      exact sub_eq_zero.mp h
    let Y₀ : 𝔤 := Y.val
    have hb : (groupTangentConjugation I b : E →L[ℝ] E) = A.comp (NormedSpace.exp (T Y)) := by
      change (groupTangentConjugation I (a * boundarylessOneParameterSubgroup Y₀
        (Multiplicative.ofAdd 1)) : E →L[ℝ] E) = _
      rw [groupTangentConjugation_mul,
        groupTangentConjugation_boundarylessOneParameterSubgroup I, one_smul]
      rfl
    have hexp : A (NormedSpace.exp (T Y) w) = A w := by
      rw [har]
      change (A.comp (NormedSpace.exp (T Y))) w = _
      rw [← hb]
      exact hbr
    have hexpr : NormedSpace.exp (T Y) w = w :=
      (groupTangentConjugationLieEquiv I a).injective hexp
    have hP := DFunLike.congr_fun (exp_sub_one_eq_expDifferenceFactor_mul (T Y)) w
    change NormedSpace.exp (T Y) w - w = expDifferenceFactor (T Y) (T Y w) at hP
    rw [hexpr, sub_self] at hP
    have hTr : T Y w = 0 := by
      obtain ⟨Q, hQ⟩ := hunit
      have h := congrArg (fun x : E => (↑Q⁻¹ : E →L[ℝ] E) x) hP.symm
      rw [map_zero, ← hQ] at h
      change ((↑Q⁻¹ : E →L[ℝ] E) * ↑Q) (T Y w) = 0 at h
      rwa [Units.inv_mul] at h
    rw [hr]
    change w = expDifferenceFactor (T Y) w
    exact (expDifferenceFactor_apply_of_apply_eq_zero hTr).symm
  unfold inverseFormCovectorPairing
  change m (covectorRepresenter B hB _ l) + Complex.I * m (covectorRepresenter B hB _ l) = _
  rw [hpres Complex.reLm, hpres Complex.imLm]
  rfl

/-- The first-derivative pairing for the constant quadratic operator
    of the restricted form on the fixed Lie algebra. -/
def fixedSliceCasimirEnergy (hclass : IsHarishChandraClass (G := G) I) (a : G)
    (ha : IsCompl Orbit(a) (LinearMap.ker (conjugationDifference I a)))
    (f g : Fixed(a) → ℂ) (Y : Fixed(a)) : ℂ :=
  inverseFormCovectorPairing (harishChandraFixedInvariantForm I hclass a)
    (harishChandraFixedInvariantForm_nondegenerate I hclass a ha)
    (fderiv ℝ f Y).toLinearMap (fderiv ℝ g Y).toLinearMap

set_option maxHeartbeats 1000000 in
/-- The Casimir energy with a locally invariant first test agrees on
    the slice with the constant quadratic energy of the two pullbacks. -/
theorem eventually_leftCasimirEnergy_translatedCentralizerExponential
    (hclass : IsHarishChandraClass (G := G) I) (a : G)
    (ha : IsCompl Orbit(a) (LinearMap.ker (conjugationDifference I a)))
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ 𝔤) :
    ∀ᶠ Y : Fixed(a) in 𝓝 0, ∀ (f g : Test),
      IsConjugationInvariantNear f (translatedCentralizerExponential I a Y) →
      leftCasimirEnergy I hclass b f g (translatedCentralizerExponential I a Y) =
        fixedSliceCasimirEnergy I hclass a ha
          (fun z => f.val (translatedCentralizerExponential I a z))
          (fun z => g.val (translatedCentralizerExponential I a z)) Y := by
  filter_upwards [eventually_mfderiv_translatedCentralizerExponential_of_invariant I a ha,
    eventually_inverseFormCovectorPairing_translatedCentralizerExponential I hclass a ha] with Y hfderiv hpair
  intro f g hInv
  let x := translatedCentralizerExponential I a Y
  let l : 𝔤 →ₗ[ℝ] ℂ := (rightTranslatedDifferential I f x).toLinearMap
  let m : 𝔤 →ₗ[ℝ] ℂ := (rightTranslatedDifferential I g x).toLinearMap
  have hf := f.contMDiff.mdifferentiable (by simp) x
  have hg := g.contMDiff.mdifferentiable (by simp) x
  have hl := rightTranslatedDifferential_comp_adjoint I hf hInv
  have hl' : l.comp (groupTangentConjugationLieEquiv I x).toLinearMap = l :=
    congrArg ContinuousLinearMap.toLinearMap hl
  calc
    _ = inverseFormCovectorPairing (harishChandraInvariantForm I hclass)
        (harishChandraInvariantForm_nondegenerate I hclass) l m :=
      leftCasimirEnergy_eq_inverseFormCovectorPairing I hclass b f g x
    _ = _ := hpair m hl'
    _ = _ := by
      let F (z : Fixed(a)) := f.val (translatedCentralizerExponential I a z)
      let K (z : Fixed(a)) := g.val (translatedCentralizerExponential I a z)
      have hF : (mfderiv 𝓘(ℝ, Fixed(a)) 𝓘(ℝ, ℂ) F Y : Fixed(a) →L[ℝ] ℂ) =
          fderiv ℝ F Y := mfderiv_eq_fderiv
      have hK : (mfderiv 𝓘(ℝ, Fixed(a)) 𝓘(ℝ, ℂ) K Y : Fixed(a) →L[ℝ] ℂ) =
          fderiv ℝ K Y := mfderiv_eq_fderiv
      exact congrArg₂ (inverseFormCovectorPairing (harishChandraFixedInvariantForm I hclass a)
        (harishChandraFixedInvariantForm_nondegenerate I hclass a ha))
        (congrArg ContinuousLinearMap.toLinearMap ((hfderiv hf hInv).symm.trans hF))
        (congrArg ContinuousLinearMap.toLinearMap
          ((mfderiv_translatedCentralizerExponential I a Y hg).symm.trans hK))

end Langlands.Archimedean

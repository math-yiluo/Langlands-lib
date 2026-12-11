import Langlands.Representation.Archimedean.HarishChandraExponentialDifferential
import Langlands.Representation.Archimedean.HarishChandraExponentialDistributionDescent

/-! # The right coordinate derivative on an exponential conjugation slice -/

open Function MeasureTheory Set
open scoped ContDiff Interval Manifold Topology

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

open Langlands.Analysis Langlands.Geometry.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [Group G] [ChartedSpace H G] [LieGroup I ∞ G]

section Product

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [LieGroup I ∞ G] in
@[simp]
theorem rightCoordinateDerivative_const (g : G) (p : F) :
    rightCoordinateDerivative I (fun _ : F => g) p = 0 := mfderiv_const

theorem rightCoordinateDerivative_inv {f : F → G} {p : F}
    (hf : MDifferentiableAt 𝓘(ℝ, F) I f p) :
    let B : E →L[ℝ] E := groupTangentConjugation I (f p)⁻¹
    rightCoordinateDerivative I (fun q => (f q)⁻¹) p = -(B.comp (rightCoordinateDerivative I f p)) := by
  intro B
  have hi := ((contMDiff_inv (I := I) (G := G) (n := ∞)).mdifferentiable (by simp) (f p)).comp p hf
  have h := rightCoordinateDerivative_mul I hi hf
  change rightCoordinateDerivative I (fun q => (f q)⁻¹ * f q) p =
    rightCoordinateDerivative I (fun q => (f q)⁻¹) p + B.comp (rightCoordinateDerivative I f p) at h
  rw [show (fun q => (f q)⁻¹ * f q) = fun _ => (1 : G) from funext fun _ => inv_mul_cancel _,
    rightCoordinateDerivative_const] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- In a varying conjugation, the differentiations of the conjugating
    factor contribute the difference of the identity and the final adjoint action. -/
theorem rightCoordinateDerivative_conjugation_family {f k : F → G} {p : F}
    (hf : MDifferentiableAt 𝓘(ℝ, F) I f p) (hk : MDifferentiableAt 𝓘(ℝ, F) I k p) :
    let B : E →L[ℝ] E := groupTangentConjugation I (k p)
    let C : E →L[ℝ] E := groupTangentConjugation I (k p * f p * (k p)⁻¹)
    rightCoordinateDerivative I (fun q => k q * f q * (k q)⁻¹) p =
      (1 - C).comp (rightCoordinateDerivative I k p) + B.comp (rightCoordinateDerivative I f p) := by
  intro B C
  have hi := ((contMDiff_inv (I := I) (G := G) (n := ∞)).mdifferentiable (by simp) (k p)).comp p hk
  have hkg : MDifferentiableAt 𝓘(ℝ, F) I (fun q => k q * f q) p :=
    ((contMDiff_mul (G := G) I ∞).mdifferentiable (by simp) _).comp p (hk.prodMk hf)
  let P : E →L[ℝ] E := groupTangentConjugation I (k p * f p)
  let Q : E →L[ℝ] E := groupTangentConjugation I (k p)⁻¹
  have h := rightCoordinateDerivative_mul I hkg hi
  change rightCoordinateDerivative I (fun q => k q * f q * (k q)⁻¹) p =
    rightCoordinateDerivative I (fun q => k q * f q) p +
      P.comp (rightCoordinateDerivative I (fun q => (k q)⁻¹) p) at h
  have hki : rightCoordinateDerivative I (fun q => (k q)⁻¹) p =
      -(Q.comp (rightCoordinateDerivative I k p)) := rightCoordinateDerivative_inv I hk
  rw [rightCoordinateDerivative_mul I hk hf, hki] at h
  apply ContinuousLinearMap.ext
  intro y
  have h' := congrArg (fun L : F →L[ℝ] E => L y) h
  let u := rightCoordinateDerivative I k p y
  let v := rightCoordinateDerivative I f p y
  change _ = u + B v + P (-(Q u)) at h'
  change _ = u - C u + B v
  rw [h', map_neg]
  have hc : C = P.comp Q := groupTangentConjugation_mul I _ _
  rw [hc]
  change u + B v + -(P (Q u)) = u - P (Q u) + B v
  abel

private theorem rightCoordinateDerivative_compCLM {f : E → G} (A : F →L[ℝ] E) (p : F)
    (hf : MDifferentiableAt 𝓘(ℝ, E) I f (A p)) :
    rightCoordinateDerivative I (f ∘ A) p = (rightCoordinateDerivative I f (A p)).comp A := by
  let g (x : E) := f x * (f (A p))⁻¹
  have hg : MDifferentiableAt 𝓘(ℝ, E) I g (A p) :=
    (mdifferentiableAt_mul_right (I := I)).comp (A p) hf
  exact (hg.hasMFDerivAt.comp p A.hasFDerivAt.hasMFDerivAt).mfderiv

end Product

variable [I.Boundaryless] [T2Space G] [FiniteDimensional ℝ E]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

local notation "Orbit(" a ")" => LinearMap.range (conjugationDifference I a)
private abbrev fixedLieModule (a : G) : Submodule ℝ E := (realAdjointFixedSubalgebra I a).toSubmodule
local notation "Fixed(" a ")" => fixedLieModule I a
local notation "Params(" a ")" => Orbit(a) × Fixed(a)

/-- Conjugation of the exponential acts on its tangent parameter by the adjoint action. -/
theorem conjugation_boundarylessExponential (g : G) (X : E) :
    g * boundarylessExponential I X * g⁻¹ =
      boundarylessExponential I (groupTangentConjugation I g X) := by
  let γ (t : ℝ) := boundarylessOneParameterSubgroup (I := I) (G := G) X (Multiplicative.ofAdd t)
  let Y : E := groupTangentConjugation I g X
  let η (t : ℝ) := boundarylessOneParameterSubgroup (I := I) (G := G) Y (Multiplicative.ofAdd t)
  have hγ : IsMIntegralCurve γ (mulInvariantVectorField (I := I) (G := G) X) :=
    isMIntegralCurve_boundarylessOneParameterSubgroup X
  have hc : IsMIntegralCurve (fun t => g * γ t * g⁻¹)
      (mulInvariantVectorField (I := I) (G := G) Y) := by
    intro t
    have hd := (mdifferentiableAt_conjugation I g (γ t)).hasMFDerivAt.comp t (hγ t)
    refine hd.congr_mfderiv (ContinuousLinearMap.ext fun s => ?_)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply, map_smul]
    rw [show mfderiv I I (fun u : G => g * u * g⁻¹) (γ t)
        (mulInvariantVectorField X (γ t)) =
        mulInvariantVectorField Y (g * γ t * g⁻¹) from
      mfderiv_conjugation_mul_left_apply I g (γ t) X]
  have hv : ContMDiff I I.tangent 1
      (fun z : G => (⟨z, mulInvariantVectorField (I := I) (G := G) Y z⟩ : TangentBundle I G)) :=
    (contMDiff_mulInvariantVectorField Y).of_le (by simp)
  have h := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0)
    hv hc (isMIntegralCurve_boundarylessOneParameterSubgroup Y) (by simp [γ])
  exact congrFun h 1

omit [I.Boundaryless] [T2Space G] in
private theorem adjoint_fixed (a : G) (Y : Fixed(a)) :
    groupTangentConjugation I a (Y : E) = (Y : E) :=
  sub_eq_zero.mp (LinearMap.mem_ker.mp Y.property)

theorem commute_translatedCentralizerExponential (a : G) (Y : Fixed(a)) :
    Commute a (translatedCentralizerExponential I a Y) := by
  have h := conjugation_boundarylessExponential I a (Y : E)
  rw [adjoint_fixed I a Y] at h
  have hc : Commute a (boundarylessExponential I (Y : E)) :=
    mul_inv_eq_iff_eq_mul.mp h
  exact (Commute.refl a).mul_right hc

omit [T2Space G] in
private theorem adjoint_commute_expDifferenceFactor (a : G) (Y : Fixed(a)) :
    let A : E →L[ℝ] E := groupTangentConjugation I a
    Commute A (expDifferenceFactor (continuousLieAdjoint (G := G) I (Y : E))) := by
  intro A
  let T := continuousLieAdjoint (G := G) I (Y : E)
  have h : Commute A T := by
    apply ContinuousLinearMap.ext
    intro x
    change groupTangentConjugation I a (continuousLieAdjoint (G := G) I (Y : E) x) =
      continuousLieAdjoint (G := G) I (Y : E) (groupTangentConjugation I a x)
    rw [continuousLieAdjoint_apply, groupTangentConjugation_lie I a,
      adjoint_fixed I a Y, continuousLieAdjoint_apply]
  let L := ContinuousLinearMap.mul ℝ (E →L[ℝ] E) A
  let R := (ContinuousLinearMap.mul ℝ (E →L[ℝ] E)).flip A
  let u (t : ℝ) := NormedSpace.exp (t • T)
  have hu : Continuous u := by
    have he : Continuous (NormedSpace.exp : (E →L[ℝ] E) → E →L[ℝ] E) :=
      continuous_iff_continuousAt.mpr fun S => (NormedSpace.exp_analytic (𝕂 := ℝ) S).continuousAt
    exact he.comp (continuous_id.smul continuous_const)
  have hEq : (fun t => L (u t)) = fun t => R (u t) :=
    funext fun t => (h.smul_right t).exp_right.eq
  change L (∫ t in (0 : ℝ)..1, u t) = R (∫ t in (0 : ℝ)..1, u t)
  rw [← L.intervalIntegral_comp_comm (hu.intervalIntegrable _ _),
    ← R.intervalIntegral_comp_comm (hu.intervalIntegrable _ _), hEq]

/-- The derivative of the slice exponential, restricted to the fixed space. -/
def fixedExponentialDerivative (a : G) (Y : Fixed(a)) : Fixed(a) →L[ℝ] Fixed(a) :=
  let A : E →L[ℝ] E := groupTangentConjugation I a
  let B := expDifferenceFactor (continuousLieAdjoint (G := G) I (Y : E))
  B.restrict fun x hx => by
    change A (B x) - B x = 0
    have h := congrArg (fun T : E →L[ℝ] E => T x) (adjoint_commute_expDifferenceFactor I a Y).eq
    change A (B x) = B (A x) at h
    have hxFix : A x = x := adjoint_fixed I a ⟨x, hx⟩
    rw [h, hxFix, sub_self]

private theorem adjoint_one_sub_mapsTo_orbit (a : G) (Y : Fixed(a)) :
    let B : E →L[ℝ] E := groupTangentConjugation I (translatedCentralizerExponential I a Y)
    MapsTo (1 - B : E →L[ℝ] E) (Orbit(a) : Set E) (Orbit(a) : Set E) := by
  intro B x hx
  obtain ⟨z, rfl⟩ := hx
  let A : E →L[ℝ] E := groupTangentConjugation I a⁻¹
  have hc : Commute A B := by
    change A.comp B = B.comp A
    rw [← groupTangentConjugation_mul, ← groupTangentConjugation_mul,
      (commute_translatedCentralizerExponential I a Y).inv_left.eq]
  refine ⟨(1 - B) z, ?_⟩
  have hz := congrArg (fun L : E →L[ℝ] E => L z) hc.eq
  change A (B z) = B (A z) at hz
  change A (z - B z) - (z - B z) = A z - z - B (A z - z)
  rw [map_sub, map_sub, hz]
  abel

/-- The infinitesimal orbit operator on the transverse range along the
    translated exponential slice. -/
def exponentialSliceOrbitDerivative (a : G) (Y : Fixed(a)) : Orbit(a) →L[ℝ] Orbit(a) :=
  let A : E →L[ℝ] E := groupTangentConjugation I (translatedCentralizerExponential I a Y)
  (1 - A).restrict (adjoint_one_sub_mapsTo_orbit I a Y)

private theorem rightCoordinateDerivative_exponential_compCLM {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : F →L[ℝ] E) (p : F) :
    rightCoordinateDerivative I (boundarylessExponential (G := G) I ∘ A) p =
      (expDifferenceFactor (continuousLieAdjoint (G := G) I (A p))).comp A := by
  rw [rightCoordinateDerivative_compCLM I A p
    ((contMDiff_boundarylessExponential (G := G) I).mdifferentiable (by simp) _),
    rightCoordinateDerivative_boundarylessExponential]

/-- At zero orbit parameter, the right-translated coordinate derivative
    is block diagonal for the transverse range and fixed space. -/
theorem rightCoordinateDerivative_fixedExponentialConjugationSlice_zero_fst
    (a : G) (Y : Fixed(a)) (w : Params(a)) :
    rightCoordinateDerivative I (fixedExponentialConjugationSlice I a) (0, Y) w =
      (exponentialSliceOrbitDerivative I a Y w.1 : E) + (fixedExponentialDerivative I a Y w.2 : E) := by
  let p : Params(a) := (0, Y)
  let L : Params(a) →L[ℝ] E := (Orbit(a)).subtypeL.comp (ContinuousLinearMap.fst ℝ _ _)
  let M : Params(a) →L[ℝ] E := (Fixed(a)).subtypeL.comp (ContinuousLinearMap.snd ℝ _ _)
  let k := boundarylessExponential (G := G) I ∘ L
  let f := boundarylessExponential (G := G) I ∘ M
  let b (q : Params(a)) := a * f q
  have hk : MDifferentiableAt 𝓘(ℝ, Params(a)) I k p :=
    ((contMDiff_boundarylessExponential I).comp L.contDiff.contMDiff).mdifferentiable (by simp) p
  have hf : MDifferentiableAt 𝓘(ℝ, Params(a)) I f p :=
    ((contMDiff_boundarylessExponential I).comp M.contDiff.contMDiff).mdifferentiable (by simp) p
  have hc : MDifferentiableAt 𝓘(ℝ, Params(a)) I (fun _ => a) p := mdifferentiableAt_const
  have hb : MDifferentiableAt 𝓘(ℝ, Params(a)) I b p :=
    ((contMDiff_mul (G := G) I ∞).mdifferentiable (by simp) _).comp p (hc.prodMk hf)
  have hk₀ : k p = 1 := by simp [k, L, p]
  have hb₀ : b p = translatedCentralizerExponential I a Y := rfl
  have hL₀ : L p = 0 := rfl
  have hdK : rightCoordinateDerivative I k p = L := by
    rw [rightCoordinateDerivative_exponential_compCLM I L p, hL₀, map_zero, expDifferenceFactor_zero]
    rfl
  have hdB : rightCoordinateDerivative I b p w = (fixedExponentialDerivative I a Y w.2 : E) := by
    have h := congrArg (fun Q : Params(a) →L[ℝ] E => Q w) (rightCoordinateDerivative_mul I hc hf)
    rw [rightCoordinateDerivative_const, zero_add] at h
    change rightCoordinateDerivative I b p w = groupTangentConjugation I a
      (rightCoordinateDerivative I f p w) at h
    rw [rightCoordinateDerivative_exponential_compCLM I M p] at h
    have h' := adjoint_fixed I a (fixedExponentialDerivative I a Y w.2)
    exact h.trans h'
  have hd := congrArg (fun Q : Params(a) →L[ℝ] E => Q w)
    (rightCoordinateDerivative_conjugation_family I hb hk)
  rw [hk₀, hb₀, one_mul, inv_one, mul_one, groupTangentConjugation_one, hdK] at hd
  change _ = (exponentialSliceOrbitDerivative I a Y w.1 : E) + rightCoordinateDerivative I b p w at hd
  rw [hdB] at hd
  exact hd

omit [I.Boundaryless] [T2Space G] in
private theorem isCompl_orbit_fixedLieModule (a : G)
    (ha : IsCompl Orbit(a) (LinearMap.ker (conjugationDifference I a))) :
    IsCompl Orbit(a) Fixed(a) := by
  have h : fixedLieModule I a = LinearMap.ker (conjugationDifference I a⁻¹) := by
    unfold fixedLieModule realAdjointFixedSubalgebra conjugationDifference
    rw [inv_inv]
    rfl
  rwa [h, ker_conjugationDifference_inv]

/-- Sum of the transverse and fixed parameters, when their subspaces are complementary. -/
def fixedExponentialSliceBlockEquiv (a : G)
    (ha : IsCompl Orbit(a) (LinearMap.ker (conjugationDifference I a))) : Params(a) ≃L[ℝ] E :=
  (Submodule.prodEquivOfIsCompl _ _ (isCompl_orbit_fixedLieModule I a ha)).toContinuousLinearEquiv

omit [I.Boundaryless] [T2Space G] in
@[simp]
theorem fixedExponentialSliceBlockEquiv_apply (a : G)
    (ha : IsCompl Orbit(a) (LinearMap.ker (conjugationDifference I a))) (w : Params(a)) :
    fixedExponentialSliceBlockEquiv I a ha w = (w.1 : E) + (w.2 : E) := rfl

/-- The coordinate density on the slice is the product of the absolute
    determinants of the orbit map and the restricted exponential derivative. -/
theorem fixedExponentialSliceDensity_zero_fst (a : G)
    (ha : IsCompl Orbit(a) (LinearMap.ker (conjugationDifference I a))) (Y : Fixed(a)) :
    fixedExponentialSliceDensity I a (fixedExponentialSliceBlockEquiv I a ha) (0, Y) =
      |(exponentialSliceOrbitDerivative I a Y).det| * |(fixedExponentialDerivative I a Y).det| := by
  let L := fixedExponentialSliceBlockEquiv I a ha
  have h :
      L.symm.toContinuousLinearMap.comp (rightCoordinateDerivative I (fixedExponentialConjugationSlice I a)
        (0, Y)) = (exponentialSliceOrbitDerivative I a Y).prodMap (fixedExponentialDerivative I a Y) := by
    apply ContinuousLinearMap.ext
    intro p
    apply L.injective
    change L (L.symm (rightCoordinateDerivative I (fixedExponentialConjugationSlice I a) (0, Y) p)) =
      L (exponentialSliceOrbitDerivative I a Y p.1, fixedExponentialDerivative I a Y p.2)
    rw [L.apply_symm_apply, rightCoordinateDerivative_fixedExponentialConjugationSlice_zero_fst]
    rfl
  change |(L.symm.toContinuousLinearMap.comp (rightCoordinateDerivative I
    (fixedExponentialConjugationSlice I a) (0, Y))).det| = _
  rw [h]
  change |((exponentialSliceOrbitDerivative I a Y).toLinearMap.prodMap
    (fixedExponentialDerivative I a Y).toLinearMap).det| = _
  rw [LinearMap.det_prodMap, abs_mul]

end Langlands.Archimedean

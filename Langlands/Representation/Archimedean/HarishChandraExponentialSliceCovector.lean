import Langlands.Representation.Archimedean.HarishChandraExponentialSliceJacobian
import Langlands.Representation.Archimedean.HarishChandraRadialConjugationTrace

/-! # The differential of a locally invariant function along an exponential slice -/

open Filter Function MeasureTheory Set
open scoped ContDiff Interval Manifold Topology

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

open Langlands.Analysis Langlands.Geometry.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [Group G] [ChartedSpace H G] [LieGroup I ∞ G]

/-- The differential of a complex-valued function in right-translated tangent coordinates. -/
def rightTranslatedDifferential (f : G → ℂ) (b : G) : E →L[ℝ] ℂ :=
  mfderiv I 𝓘(ℝ, ℂ) (fun u => f (u * b)) 1

private theorem mfderiv_comp_rightTranslatedDifferential {F : Type*}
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

variable [I.Boundaryless] [T2Space G] [FiniteDimensional ℝ E]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

/-- The right-translated differential of a locally conjugation-invariant
    function at a group element is fixed by its adjoint action. -/
theorem rightTranslatedDifferential_comp_adjoint {f : G → ℂ} {b : G}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f b) (hInvariant : IsConjugationInvariantNear f b) :
    let A : E →L[ℝ] E := groupTangentConjugation I b
    (rightTranslatedDifferential I f b).comp A = rightTranslatedDifferential I f b := by
  intro A
  let k := boundarylessExponential (G := G) I
  let g (v : E) := k v * b * (k v)⁻¹
  let L := rightTranslatedDifferential I f b
  have hk : ContMDiff 𝓘(ℝ, E) I ∞ k := contMDiff_boundarylessExponential I
  have hg : ContMDiff 𝓘(ℝ, E) I ∞ g :=
    (hk.mul contMDiff_const).mul hk.inv
  have hk₀ : k 0 = 1 := boundarylessExponential_zero I
  have hg₀ : g 0 = b := by simp [g, hk₀]
  have hdK : rightCoordinateDerivative I k 0 = 1 := by
    rw [show k = boundarylessExponential I from rfl, rightCoordinateDerivative_boundarylessExponential,
      map_zero, expDifferenceFactor_zero]
  have hdG : rightCoordinateDerivative I g 0 = 1 - A := by
    have h := rightCoordinateDerivative_conjugation_family I (f := fun _ : E => b) (k := k)
      (p := 0) mdifferentiableAt_const (hk.mdifferentiable (by simp) 0)
    let C : E →L[ℝ] E := groupTangentConjugation I (k 0 * b * (k 0)⁻¹)
    let K : E →L[ℝ] E := groupTangentConjugation I (k 0)
    change rightCoordinateDerivative I g 0 =
      (1 - C).comp (rightCoordinateDerivative I k 0) +
        K.comp (rightCoordinateDerivative I (fun _ : E => b) 0) at h
    have hC : C = A := congrArg (fun u => (groupTangentConjugation I u : E →L[ℝ] E)) hg₀
    rwa [hdK, hC, rightCoordinateDerivative_const, ContinuousLinearMap.comp_zero, add_zero,
      show (1 - A).comp (1 : E →L[ℝ] E) = 1 - A from rfl] at h
  have hInv : f ∘ g =ᶠ[𝓝 (0 : E)] fun _ => f b := by
    obtain ⟨s, hs, hb, h⟩ := hInvariant
    have hs' : s ∈ 𝓝 (g 0) := hg₀.symm ▸ hs.mem_nhds hb
    filter_upwards [hg.continuous.continuousAt.eventually hs'] with v hv
    exact h b (k v) hb hv
  have hZero : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (f ∘ g) 0 : E →L[ℝ] ℂ) = 0 := by
    rw [hInv.mfderiv_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, ℂ)), mfderiv_const,
      ContinuousLinearMap.comp_zero]
  have hf' : MDifferentiableAt I 𝓘(ℝ, ℂ) f (g 0) := by rwa [hg₀]
  have hcomp := mfderiv_comp_rightTranslatedDifferential I hf' (hg.mdifferentiable (by simp) 0)
  rw [hZero, hg₀, hdG] at hcomp
  apply ContinuousLinearMap.ext
  intro v
  have hv := congrArg (fun D : E →L[ℝ] ℂ => D v) hcomp.symm
  change L (v - A v) = 0 at hv
  rw [map_sub] at hv
  exact (sub_eq_zero.mp hv).symm

private abbrev fixedLieModule (a : G) : Submodule ℝ E := (realAdjointFixedSubalgebra I a).toSubmodule
local notation "Fixed(" a ")" => fixedLieModule I a
local notation "Orbit(" a ")" => LinearMap.range (conjugationDifference I a)
local notation "Params(" a ")" => Orbit(a) × Fixed(a)

private theorem eventually_surjective_exponentialSliceOrbitDerivative (a : G)
    (ha : IsCompl Orbit(a) (LinearMap.ker (conjugationDifference I a))) :
    ∀ᶠ Y : Fixed(a) in 𝓝 0, Surjective (exponentialSliceOrbitDerivative I a Y) := by
  obtain ⟨e, h₀, he⟩ := isLocalDiffeomorphAt_fixedExponentialConjugationSlice I a ha
  let L := fixedExponentialSliceBlockEquiv I a ha
  have hloc := isLocalDiffeomorphOn_of_eqOn_openPartialHomeomorph I e.toOpenPartialHomeomorph
    e.contMDiffOn_toFun e.contMDiffOn_invFun he
  have hmap : Continuous (fun Y : Fixed(a) => ((0 : Orbit(a)), Y)) :=
    continuous_const.prodMk continuous_id
  have hNear : ∀ᶠ Y : Fixed(a) in 𝓝 0, ((0 : Orbit(a)), Y) ∈ e.source :=
    hmap.continuousAt.eventually (e.open_source.mem_nhds h₀)
  filter_upwards [hNear] with Y hY
  have hpos : 0 < fixedExponentialSliceDensity I a L (0, Y) :=
    rightCoordinateDensity_pos I L (hloc ⟨(0, Y), hY⟩)
  rw [fixedExponentialSliceDensity_zero_fst I a ha] at hpos
  have hdet : (exponentialSliceOrbitDerivative I a Y).det ≠ 0 := by
    intro h
    rw [h, abs_zero, zero_mul] at hpos
    exact lt_irrefl _ hpos
  have hker : LinearMap.ker (exponentialSliceOrbitDerivative I a Y).toLinearMap = ⊥ :=
    not_ne_iff.mp fun hk => hdet (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hk)
  exact LinearMap.surjective_of_injective (LinearMap.ker_eq_bot.mp hker)

private theorem apply_expDifferenceFactor_eq {T : E →L[ℝ] E} (L : E →L[ℝ] ℂ)
    (hL : ∀ w, L (T w) = 0) (v : E) :
    L (expDifferenceFactor T v) = L v := by
  let C := L.comp (ContinuousLinearMap.apply ℝ E v)
  let u (t : ℝ) := NormedSpace.exp (t • T)
  have hEq : (fun t => C (u t)) = fun _ => L v := by
    funext t
    have h := congrArg (fun A : E →L[ℝ] E => L (A v))
      (exp_sub_one_eq_mul_expDifferenceFactor (t • T))
    change L (u t v - v) = L (t • T (expDifferenceFactor (t • T) v)) at h
    rw [map_sub, map_smul, hL, smul_zero] at h
    exact sub_eq_zero.mp h
  have hu : Continuous u := by
    have hexp : Continuous (NormedSpace.exp : (E →L[ℝ] E) → E →L[ℝ] E) :=
      continuous_iff_continuousAt.mpr fun A => (NormedSpace.exp_analytic (𝕂 := ℝ) A).continuousAt
    exact hexp.comp (continuous_id.smul continuous_const)
  change C (∫ t in (0 : ℝ)..1, u t) = L v
  rw [← C.intervalIntegral_comp_comm (hu.intervalIntegrable _ _), hEq,
    intervalIntegral.integral_const, sub_zero, one_smul]

set_option maxHeartbeats 1000000 in
/-- Near a split base point, the translated exponential restricts the
    right-translated differential of a locally invariant function to the fixed space. -/
theorem eventually_mfderiv_translatedCentralizerExponential_of_invariant (a : G)
    (ha : IsCompl Orbit(a) (LinearMap.ker (conjugationDifference I a))) :
    ∀ᶠ Y : Fixed(a) in 𝓝 0, ∀ {f : G → ℂ},
      MDifferentiableAt I 𝓘(ℝ, ℂ) f (translatedCentralizerExponential I a Y) →
      IsConjugationInvariantNear f (translatedCentralizerExponential I a Y) →
      (mfderiv 𝓘(ℝ, Fixed(a)) 𝓘(ℝ, ℂ) (fun z : Fixed(a) =>
        f (translatedCentralizerExponential I a z)) Y : Fixed(a) →L[ℝ] ℂ) =
        (rightTranslatedDifferential I f (translatedCentralizerExponential I a Y)).comp
          (Fixed(a)).subtypeL := by
  let T : Fixed(a) →L[ℝ] E →L[ℝ] E :=
    (continuousLieAdjoint (G := G) I).comp (Fixed(a)).subtypeL
  have hT : Tendsto T (𝓝 0) (𝓝 0) := by
    have h := T.continuous.continuousAt (x := 0)
    rw [ContinuousAt, map_zero] at h
    exact h
  filter_upwards [eventually_surjective_exponentialSliceOrbitDerivative I a ha,
    hT.eventually eventually_isUnit_expDifferenceFactor] with Y hOrb hUnit
  intro f hf hInvariant
  let b := translatedCentralizerExponential I a Y
  let L := rightTranslatedDifferential I f b
  let A : E →L[ℝ] E := groupTangentConjugation I a
  let B : E →L[ℝ] E := groupTangentConjugation I b
  let P := expDifferenceFactor (T Y)
  have hLB : L.comp B = L := rightTranslatedDifferential_comp_adjoint I hf hInvariant
  have hLOrb (w : Orbit(a)) : L (w : E) = 0 := by
    obtain ⟨v, rfl⟩ := hOrb w
    have h : L (B (v : E)) = L (v : E) :=
      congrArg (fun D : E →L[ℝ] ℂ => D (v : E)) hLB
    change L ((v : E) - B (v : E)) = 0
    rw [map_sub, h, sub_self]
  have hLA : L.comp A = L := by
    have hD : A.toLinearMap - 1 = conjugationDifference I a⁻¹ := by
      unfold conjugationDifference
      rw [inv_inv]
      rfl
    apply ContinuousLinearMap.ext
    intro v
    have hv : A v - v ∈ Orbit(a) := by
      rw [← range_conjugationDifference_inv I a, ← hD]
      exact ⟨v, rfl⟩
    have h' := hLOrb ⟨A v - v, hv⟩
    change L (A v - v) = 0 at h'
    rwa [map_sub, sub_eq_zero] at h'
  have hB : B = A.comp (NormedSpace.exp (T Y)) := by
    change groupTangentConjugation I (translatedCentralizerExponential I a Y) = _
    rw [translatedCentralizerExponential, groupTangentConjugation_mul,
      groupTangentConjugation_boundarylessOneParameterSubgroup I, one_smul]
    rfl
  have hLT (w : E) : L (T Y w) = 0 := by
    obtain ⟨Q, hQ⟩ := hUnit
    let v := (↑Q⁻¹ : E →L[ℝ] E) w
    have hPv : P v = w := by
      change (expDifferenceFactor (T Y) * (↑Q⁻¹ : E →L[ℝ] E)) w = w
      rw [← hQ, Units.mul_inv]
      rfl
    have h := congrArg (fun D : E →L[ℝ] ℂ => D v) hLB
    rw [hB] at h
    change (L.comp A) (NormedSpace.exp (T Y) v) = L v at h
    rw [hLA] at h
    have hh := congrArg (fun D : E →L[ℝ] E => L (D v))
      (exp_sub_one_eq_mul_expDifferenceFactor (T Y))
    change L (NormedSpace.exp (T Y) v - v) = L (T Y (P v)) at hh
    rw [map_sub, h, sub_self, hPv] at hh
    exact hh.symm
  let g := fixedExponentialConjugationSlice I a
  let J := ContinuousLinearMap.inr ℝ Orbit(a) Fixed(a)
  have hg := contMDiff_fixedExponentialConjugationSlice I a
  have hJ (z : Fixed(a)) : g (J z) = translatedCentralizerExponential I a z := by
    change boundarylessExponential (G := G) I 0 * translatedCentralizerExponential I a z *
      (boundarylessExponential (G := G) I 0)⁻¹ = _
    simp
  have hf' : MDifferentiableAt I 𝓘(ℝ, ℂ) f (g (J Y)) := by rw [hJ]; exact hf
  have hfg := mfderiv_comp_rightTranslatedDifferential I hf' (hg.mdifferentiable (by simp) (J Y))
  have hfpg := hf'.comp (J Y) (hg.mdifferentiable (by simp) (J Y))
  have hcomp := (hfpg.hasMFDerivAt.comp Y J.hasFDerivAt.hasMFDerivAt).mfderiv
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
  change L (rightCoordinateDerivative I g (0, Y) (0, w)) = L (w : E)
  rw [rightCoordinateDerivative_fixedExponentialConjugationSlice_zero_fst I a Y]
  simp only [map_zero, Submodule.coe_zero, zero_add]
  exact apply_expDifferenceFactor_eq L hLT (w : E)

end Langlands.Archimedean

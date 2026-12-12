import Langlands.Representation.Archimedean.HarishChandraExponentialSliceEnergyCorrection
import Langlands.Representation.Archimedean.InfinitesimalConjugationInvariance

noncomputable section

open Function Set
open scoped ContDiff Manifold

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
private abbrev fixedLieModule (a : G) : Submodule ℝ E := (realAdjointFixedSubalgebra I a).toSubmodule
local notation "Fixed(" a ")" => fixedLieModule I a
local notation "Orbit(" a ")" => LinearMap.range (conjugationDifference I a)
local notation "Params(" a ")" => Orbit(a) × Fixed(a)

private theorem mfderiv_comp_boundarylessExponential_zero {f : G → ℂ}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f 1) :
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (f ∘ boundarylessExponential (G := G) I) 0 : E →L[ℝ] ℂ) =
      mfderiv I 𝓘(ℝ, ℂ) f 1 := by
  let e := boundarylessExponential (G := G) I
  have h₀ : e 0 = 1 := boundarylessExponential_zero I
  have hf' : MDifferentiableAt I 𝓘(ℝ, ℂ) f (e 0) := by rwa [h₀]
  have h := (hf'.hasMFDerivAt.comp 0 (hasMFDerivAt_boundarylessExponential_zero I)).mfderiv
  apply ContinuousLinearMap.ext
  intro v
  have hv := DFunLike.congr_fun h v
  change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (f ∘ e) 0 : E →L[ℝ] ℂ) v =
    (mfderiv I 𝓘(ℝ, ℂ) f (e 0) : E →L[ℝ] ℂ) v at hv
  rwa [h₀] at hv

/-- The right-translated differential of a smooth function varies smoothly
    along a smoothly parametrized group element. -/
theorem contDiff_rightTranslatedDifferential_comp {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : G → ℂ} {g : F → G}
    (hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ f) (hg : ContMDiff 𝓘(ℝ, F) I ∞ g) :
    ContDiff ℝ ∞ (fun p => rightTranslatedDifferential I f (g p)) := by
  let K (p : F) (v : E) := f (boundarylessExponential (G := G) I v * g p)
  have hK : ContDiff ℝ ∞ (uncurry K) :=
    (hf.comp (((contMDiff_boundarylessExponential (G := G) I).comp contDiff_snd.contMDiff).mul
      (hg.comp contDiff_fst.contMDiff))).contDiff
  have hder := hK.fderiv (g := fun _ => (0 : E)) contDiff_const (by simp : ∞ + 1 ≤ ∞)
  have heq : (fun p => fderiv ℝ (K p) 0) = fun p => rightTranslatedDifferential I f (g p) := by
    funext p
    let q (u : G) := f (u * g p)
    have hq : ContMDiff I 𝓘(ℝ, ℂ) ∞ q := hf.comp (contMDiff_id.mul contMDiff_const)
    have h := mfderiv_comp_boundarylessExponential_zero I (hq.mdifferentiable (by simp) 1)
    exact (mfderiv_eq_fderiv (f := K p)).symm.trans h
  exact heq ▸ hder

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space G] in
/-- Under conjugation by a fixed element, right-translated differentials
    pull back through its adjoint action. -/
theorem rightTranslatedDifferential_conjugation (k b : G) {f : G → ℂ}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f (k * b * k⁻¹)) :
    rightTranslatedDifferential I (fun z => f (k * z * k⁻¹)) b =
      (rightTranslatedDifferential I f (k * b * k⁻¹)).comp (groupTangentConjugation I k) := by
  let C (u : G) := k * u * k⁻¹
  let q (u : G) := f (u * C b)
  have hC : ContMDiff I I ∞ C := (contMDiff_const.mul contMDiff_id).mul contMDiff_const
  have hC₀ : C 1 = 1 := by simp [C]
  have hq : MDifferentiableAt I 𝓘(ℝ, ℂ) q (C 1) := by
    rw [hC₀]
    have hf' : MDifferentiableAt I 𝓘(ℝ, ℂ) f ((1 : G) * C b) := by
      rw [one_mul]
      exact hf
    exact hf'.comp 1 mdifferentiableAt_mul_right
  have hd := mfderiv_comp 1 hq (hC.mdifferentiable (by simp) 1)
  have heq : q ∘ C = fun u => f (C (u * b)) := by
    funext u
    apply congrArg f
    simp only [C]
    group
  rw [hC₀, heq] at hd
  exact hd

/-- An infinitesimal conjugation vector in right-translated coordinates
    is the generator minus its adjoint transform at the orbit point. -/
theorem mfderiv_apply_conjugationTangent_eq (b : G) (X : 𝔤) {f : G → ℂ}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f b) :
    (mfderiv I 𝓘(ℝ, ℂ) f b) (conjugationTangent I X b) =
      rightTranslatedDifferential I f b (X - groupTangentConjugation I b X) := by
  let e := boundarylessExponential (G := G) I
  let o (u : G) := u * b * u⁻¹
  let k := o ∘ e
  have ho : ContMDiff I I ∞ o := (contMDiff_id.mul contMDiff_const).mul (contMDiff_inv I ∞)
  have ho₀ : o 1 = b := by simp [o]
  have hk := ho.comp (contMDiff_boundarylessExponential (G := G) I)
  have hk₀ : k 0 = b := by
    change o (e 0) = b
    rw [show e 0 = 1 from boundarylessExponential_zero I, ho₀]
  have hf₀ : MDifferentiableAt I 𝓘(ℝ, ℂ) f (o 1) := by rwa [ho₀]
  have hf₁ : MDifferentiableAt I 𝓘(ℝ, ℂ) f (k 0) := by rwa [hk₀]
  have hfo := hf₀.comp 1 (ho.mdifferentiable (by simp) 1)
  have hchain := mfderiv_comp 1 hf₀ (ho.mdifferentiable (by simp) 1)
  rw [ho₀] at hchain
  have hcomp := mfderiv_comp_rightTranslatedDifferential_eq I hf₁ (hk.mdifferentiable (by simp) 0)
  have hex := mfderiv_comp_boundarylessExponential_zero I hfo
  change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (f ∘ k) 0 : E →L[ℝ] ℂ) = mfderiv I 𝓘(ℝ, ℂ) (f ∘ o) 1 at hex
  have he₀ : e 0 = 1 := boundarylessExponential_zero I
  have hR : rightCoordinateDerivative I e 0 = ContinuousLinearMap.id ℝ E := by
    rw [rightCoordinateDerivative_boundarylessExponential, map_zero, expDifferenceFactor_zero]
    rfl
  have hD := rightCoordinateDerivative_conjugation_family I (p := (0 : E))
    (f := fun _ => b) (k := e) mdifferentiableAt_const
    ((contMDiff_boundarylessExponential (G := G) I).mdifferentiable (by simp) 0)
  let B : E →L[ℝ] E := groupTangentConjugation I (e 0 * b * (e 0)⁻¹)
  let A : E →L[ℝ] E := groupTangentConjugation I (e 0)
  have hzero : rightCoordinateDerivative I (fun _ : E => b) 0 = 0 := rightCoordinateDerivative_const I b 0
  change rightCoordinateDerivative I k 0 =
    (1 - B).comp (rightCoordinateDerivative I e 0) + A.comp
      (rightCoordinateDerivative I (fun _ : E => b) 0) at hD
  rw [hR, hzero, ContinuousLinearMap.comp_zero, add_zero,
    ContinuousLinearMap.comp_id] at hD
  have hB : B = (groupTangentConjugation I b : E →L[ℝ] E) := by
    change (groupTangentConjugation I (e 0 * b * (e 0)⁻¹) : E →L[ℝ] E) = _
    rw [he₀, one_mul, inv_one, mul_one]
  rw [hB] at hD
  rw [hex, hchain, hk₀, hD] at hcomp
  exact DFunLike.congr_fun hcomp X

private def continuousFormRepresenter (B : LinearMap.BilinForm ℝ E) (hB : B.Nondegenerate)
    (c : ℂ →ₗ[ℝ] ℝ) : (E →L[ℝ] ℂ) →L[ℝ] E :=
  ({ toFun := fun l => covectorRepresenter B hB c l.toLinearMap
     map_add' := fun l m => by simp [covectorRepresenter, LinearMap.comp_add]
     map_smul' := fun r l => by simp [covectorRepresenter, LinearMap.comp_smul] } :
    (E →L[ℝ] ℂ) →ₗ[ℝ] E).toContinuousLinearMap

private def exponentialOrbitElement (a : G) (x : Orbit(a)) : G :=
  boundarylessExponential I x.val

private def exponentialChartCovector (a : G) (f : G → ℂ) (p : Params(a)) : E →L[ℝ] ℂ :=
  (rightTranslatedDifferential I f (fixedExponentialConjugationSlice I a p)).comp
    (groupTangentConjugation I (exponentialOrbitElement I a p.1))

/-- Conjugation parameters for the energy correction over the full chart. -/
def exponentialChartEnergyLift (hclass : IsHarishChandraClass (G := G) I) (a : G)
    (ha : IsCompl Orbit(a) (LinearMap.ker (conjugationDifference I a))) (c : ℂ →ₗ[ℝ] ℝ)
    (f : G → ℂ) (p : Params(a)) : E :=
  let A : E →L[ℝ] E := groupTangentConjugation I (exponentialOrbitElement I a p.1)
  A (exponentialSliceEnergyLift (E := E) I hclass a ha p.2 c
    (exponentialChartCovector I a f p).toLinearMap)

private theorem contMDiff_exponentialOrbitElement (a : G) :
    ContMDiff 𝓘(ℝ, Orbit(a)) I ∞ (exponentialOrbitElement I a) :=
  (contMDiff_boundarylessExponential (G := G) I).comp (Orbit(a)).subtypeL.contDiff.contMDiff

/-- The lifted correction parameters vary smoothly over the chart wherever
    the slice symbol lift is smooth. -/
theorem contDiffOn_exponentialChartEnergyLift (hclass : IsHarishChandraClass (G := G) I) (a : G)
    (ha : IsCompl Orbit(a) (LinearMap.ker (conjugationDifference I a))) (c : ℂ →ₗ[ℝ] ℝ)
    {f : G → ℂ} (hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ f) {V : Set Fixed(a)}
    (hV : ContDiffOn ℝ ∞ (exponentialSliceSymbolLift I a ha) V) :
    ContDiffOn ℝ ∞ (exponentialChartEnergyLift I hclass a ha c f) (univ ×ˢ V) := by
  let A (p : Params(a)) : E →L[ℝ] E := groupTangentConjugation I (exponentialOrbitElement I a p.1)
  have hA : ContDiff ℝ ∞ A :=
    ((contMDiff_groupTangentConjugation (G := G) I).comp
      ((contMDiff_exponentialOrbitElement I a).comp contDiff_fst.contMDiff)).contDiff
  have hF : ContDiff ℝ ∞ (exponentialChartCovector I a f) :=
    (contDiff_rightTranslatedDifferential_comp I hf (contMDiff_fixedExponentialConjugationSlice I a)).clm_comp hA
  let B : LinearMap.BilinForm ℝ E := harishChandraInvariantForm I hclass
  let hB : B.Nondegenerate := harishChandraInvariantForm_nondegenerate I hclass
  have hr := (continuousFormRepresenter B hB c).contDiff.comp hF
  have hL := hV.comp (s := (univ : Set Orbit(a)) ×ˢ V)
    (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : Params(a) → Fixed(a))).contDiffOn (fun _ hp => hp.2)
  exact hA.contDiffOn.clm_apply (hL.clm_apply hr.contDiffOn)

set_option maxHeartbeats 1000000 in
/-- The ambient Casimir energy equals the fixed-parameter energy plus
    two infinitesimal conjugation derivatives at every point over a
    neighborhood of the origin of the fixed Lie algebra. -/
theorem exists_leftCasimirEnergy_fixedExponentialConjugationSlice
    (hclass : IsHarishChandraClass (G := G) I) (a : G)
    (ha : IsCompl Orbit(a) (LinearMap.ker (conjugationDifference I a)))
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : Module.Basis ι ℝ 𝔤) :
    ∃ V : Set Fixed(a), IsOpen V ∧ 0 ∈ V ∧
      (∀ (c : ℂ →ₗ[ℝ] ℝ) (f : Test),
        ContDiffOn ℝ ∞ (exponentialChartEnergyLift I hclass a ha c f) (univ ×ˢ V)) ∧
      ∀ (f g : Test) (p : Params(a)), p.2 ∈ V →
        let b := fixedExponentialConjugationSlice I a p
        let X (c : ℂ →ₗ[ℝ] ℝ) : 𝔤 := exponentialChartEnergyLift (E := E) I hclass a ha c f p
        let dg : E →L[ℝ] ℂ := mfderiv I 𝓘(ℝ, ℂ) g.val b
        leftCasimirEnergy I hclass basis f g b =
          fixedSliceCasimirEnergy I hclass a ha
            (fun z => f.val (fixedExponentialConjugationSlice I a (p.1, z)))
            (fun z => g.val (fixedExponentialConjugationSlice I a (p.1, z))) p.2 +
          (dg (conjugationTangent I (X Complex.reLm) b) +
            Complex.I * dg (conjugationTangent I (X Complex.imLm) b)) := by
  obtain ⟨V, hVo, hV₀, hVd, hV⟩ := exists_exponentialSliceEnergyLift I hclass a ha
  refine ⟨V, hVo, hV₀, fun c f => contDiffOn_exponentialChartEnergyLift I hclass a ha c f.contMDiff hVd, ?_⟩
  intro f g p hp b X dg
  let k := exponentialOrbitElement I a p.1
  let x := translatedCentralizerExponential I a p.2
  have hb : b = k * x * k⁻¹ := rfl
  let A : E →L[ℝ] E := groupTangentConjugation I k
  let e := (groupTangentConjugationLieEquiv I k).toLinearEquiv
  let l : 𝔤 →ₗ[ℝ] ℂ := (exponentialChartCovector I a f p).toLinearMap
  let m : 𝔤 →ₗ[ℝ] ℂ := (exponentialChartCovector I a g p).toLinearMap
  let u : 𝔤 →ₗ[ℝ] ℂ := (rightTranslatedDifferential I f b).toLinearMap
  let v : 𝔤 →ₗ[ℝ] ℂ := (rightTranslatedDifferential I g b).toLinearMap
  let B := harishChandraInvariantForm I hclass
  let hB := harishChandraInvariantForm_nondegenerate I hclass
  let J : realAdjointFixedSubalgebra I a →ₗ[ℝ] 𝔤 :=
    (Fixed(a)).subtype.comp (fixedExponentialDerivative I a p.2).toLinearMap
  let D := exponentialSliceConjugationOperator I a p.2
  have hEnergy : leftCasimirEnergy I hclass basis f g b = inverseFormCovectorPairing B hB l m := by
    calc
      _ = inverseFormCovectorPairing B hB u v :=
        leftCasimirEnergy_eq_inverseFormCovectorPairing I hclass basis f g b
      _ = _ := (inverseFormCovectorPairing_comp_equiv B hB e
        (harishChandraInvariantForm_apply_adjoint I hclass k) u v).symm
  have hPull (F : Test) :
      (fderiv ℝ (fun z : Fixed(a) => F.val (fixedExponentialConjugationSlice I a (p.1, z))) p.2).toLinearMap =
        (exponentialChartCovector I a F p).toLinearMap.comp J := by
    let q (y : G) := F.val (k * y * k⁻¹)
    let s (z : Fixed(a)) := F.val (fixedExponentialConjugationSlice I a (p.1, z))
    have hq : MDifferentiableAt I 𝓘(ℝ, ℂ) q x :=
      (F.contMDiff.comp ((contMDiff_const.mul contMDiff_id).mul contMDiff_const)).mdifferentiable (by simp) x
    have hF : MDifferentiableAt I 𝓘(ℝ, ℂ) F.val (k * x * k⁻¹) :=
      F.contMDiff.mdifferentiable (by simp) _
    have hc := rightTranslatedDifferential_conjugation I k x hF
    have hd := mfderiv_translatedCentralizerExponential I a p.2 hq
    change (mfderiv 𝓘(ℝ, Fixed(a)) 𝓘(ℝ, ℂ) s p.2 : Fixed(a) →L[ℝ] ℂ) =
      (rightTranslatedDifferential I q x).comp
        ((Fixed(a)).subtypeL.comp (fixedExponentialDerivative I a p.2)) at hd
    change rightTranslatedDifferential I q x = _ at hc
    rw [hc] at hd
    have hds : (mfderiv 𝓘(ℝ, Fixed(a)) 𝓘(ℝ, ℂ) s p.2 : Fixed(a) →L[ℝ] ℂ) =
        fderiv ℝ s p.2 := mfderiv_eq_fderiv
    exact congrArg ContinuousLinearMap.toLinearMap (hds.symm.trans hd)
  have hSlice : inverseFormCovectorPairing (harishChandraFixedInvariantForm I hclass a)
      (harishChandraFixedInvariantForm_nondegenerate I hclass a ha) (l.comp J) (m.comp J) =
      fixedSliceCasimirEnergy I hclass a ha
        (fun z => f.val (fixedExponentialConjugationSlice I a (p.1, z)))
        (fun z => g.val (fixedExponentialConjugationSlice I a (p.1, z))) p.2 :=
    congrArg₂ _ (hPull f).symm (hPull g).symm
  let A₀ : E →L[ℝ] E := groupTangentConjugation I x
  let A₁ : E →L[ℝ] E := groupTangentConjugation I b
  have hAdj : A.comp A₀ = A₁.comp A := by
    change (groupTangentConjugation I k : E →L[ℝ] E).comp (groupTangentConjugation I x) =
      (groupTangentConjugation I b : E →L[ℝ] E).comp (groupTangentConjugation I k)
    rw [← groupTangentConjugation_mul, ← groupTangentConjugation_mul, hb]
    congr 1
    group
  have hCov (z : E) :
      m (D z) = dg (conjugationTangent I (A z) b) := by
    let Az : 𝔤 := A z
    refine Eq.trans ?_ (mfderiv_apply_conjugationTangent_eq I b Az
      (g.contMDiff.mdifferentiable (by simp) b)).symm
    change (rightTranslatedDifferential I g b) (A (z - A₀ z)) =
      (rightTranslatedDifferential I g b) (A z - A₁ (A z))
    have h := DFunLike.congr_fun hAdj z
    change A (A₀ z) = A₁ (A z) at h
    rw [map_sub, h]
  have hCorrection (c : ℂ →ₗ[ℝ] ℝ) :
      m (D (exponentialSliceEnergyLift I hclass a ha p.2 c l)) =
        dg (conjugationTangent I (X c) b) :=
    hCov (exponentialSliceEnergyLift I hclass a ha p.2 c l)
  calc
    _ = inverseFormCovectorPairing B hB l m := hEnergy
    _ = _ := hV p.2 hp l m
    _ = _ := by rw [hSlice, hCorrection Complex.reLm, hCorrection Complex.imLm]

end Langlands.Archimedean

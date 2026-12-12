import Langlands.Algebra.LieEnvelopingEquiv
import Langlands.Representation.Archimedean.CoverLieGroup
import Langlands.Representation.Archimedean.CurveDerivativeParametrix
import Langlands.Representation.Archimedean.HarishChandraEnvelopingAdjoint
import Langlands.Representation.RealReductive.InnerTypeEnvelopingCenterProof

/-! # Lie and enveloping actions in the lifted exponential charts -/

set_option autoImplicit false

noncomputable section

open Function Langlands.Algebra Langlands.Archimedean Langlands.Geometry.Manifold
  Langlands.LinearLieGroup
open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  (p : E →* G) (hp : IsFiniteCentralCover p)

local notation "𝓘R" => 𝓘(ℝ, R.lieAlgebra)
local notation "𝔤cov" => GroupLieAlgebra 𝓘R E
local notation "𝔘" => UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra
local notation "𝔘cov" => UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] 𝔤cov)

/-- In the lifted chart, tangent conjugation by a covering element is
the ambient adjoint action of its projection. -/
theorem groupTangentConjugation_cover (g : E) (X : R.lieAlgebra) :
    letI := R.coverChartedSpace p hp
    groupTangentConjugation 𝓘R g (show 𝔤cov from X) = R.adjoint (p g) X := by
  let := R.coverChartedSpace p hp
  let := R.lieGroup_cover p hp ∞
  let γ : ℝ → E := fun t => R.coverExp p (t • X)
  let c : E → E := fun v => g * v * g⁻¹
  let Y := R.adjoint (p g) X
  have h₀ : γ 0 = 1 := by simp [γ, R.coverExp_zero p hp]
  have hc : ContMDiff 𝓘R 𝓘R ∞ c := (contMDiff_const.mul contMDiff_id).mul contMDiff_const
  have hd : HasMFDerivAt 𝓘R 𝓘R c (γ 0) (groupTangentConjugation 𝓘R g) := by
    rw [h₀]
    exact (hc.mdifferentiableAt (by simp)).hasMFDerivAt
  have h₁ := hd.comp 0 (R.hasMFDerivAt_coverExp_smul p hp X)
  have h₂ := R.hasMFDerivAt_coverExp_smul p hp Y
  have he : c ∘ γ = fun t : ℝ => R.coverExp p (t • Y) := by
    funext t
    change g * R.coverExp p (t • X) * g⁻¹ = R.coverExp p (t • R.adjoint (p g) X)
    rw [← map_smul, R.coverExp_adjoint p hp]
  have h := h₁.mfderiv
  change mfderiv 𝓘(ℝ) 𝓘R (c ∘ γ) 0 = _ at h
  rw [he, h₂.mfderiv] at h
  have hX := congrArg (fun L : ℝ →L[ℝ] R.lieAlgebra => L 1) h
  change (1 : ℝ) • Y = groupTangentConjugation 𝓘R g ((1 : ℝ) • X) at hX
  rw [one_smul, one_smul] at hX
  exact hX.symm

/-- Complexification of the Lie algebra identification for a cover. -/
abbrev coverComplexLieEquiv :
    letI := R.coverChartedSpace p hp
    letI := R.lieGroup_cover p hp (minSmoothness ℝ 3)
    R.complexLieAlgebra ≃ₗ⁅ℂ⁆ ℂ ⊗[ℝ] 𝔤cov := by
  let := R.coverChartedSpace p hp
  let := R.lieGroup_cover p hp (minSmoothness ℝ 3)
  exact LieEnvelopingEquiv.complex (R.coverLieEquiv p hp)

/-- The ambient complex enveloping algebra identifies with the enveloping
algebra of the covering group. -/
abbrev coverEnvelopingEquiv :
    letI := R.coverChartedSpace p hp
    letI := R.lieGroup_cover p hp (minSmoothness ℝ 3)
    𝔘 ≃ₐ[ℂ] 𝔘cov := by
  let := R.coverChartedSpace p hp
  let := R.lieGroup_cover p hp (minSmoothness ℝ 3)
  exact LieEnvelopingEquiv.enveloping (R.coverComplexLieEquiv p hp)

/-- The enveloping algebra identification intertwines the adjoint actions. -/
theorem coverEnvelopingEquiv_adjoint (g : E) (z : 𝔘) :
    letI := R.coverChartedSpace p hp
    letI := R.lieGroup_cover p hp ∞
    letI := R.lieGroup_cover p hp (minSmoothness ℝ 3)
    R.coverEnvelopingEquiv p hp (R.envelopingAdjoint (p g) z) =
      adjointEnveloping 𝓘R g (R.coverEnvelopingEquiv p hp z) := by
  let := R.coverChartedSpace p hp
  let := R.lieGroup_cover p hp ∞
  let := R.lieGroup_cover p hp (minSmoothness ℝ 3)
  let e := R.coverEnvelopingEquiv p hp
  have h : e.toAlgHom.comp (R.envelopingAdjoint (p g)).toAlgHom =
      (adjointEnveloping 𝓘R g).comp e.toAlgHom := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro x
    change e (R.envelopingAdjoint (p g) (UniversalEnvelopingAlgebra.ι ℂ x)) =
      adjointEnveloping 𝓘R g (e (UniversalEnvelopingAlgebra.ι ℂ x))
    induction x using TensorProduct.inductionOn with
    | tmul a X =>
      simp only [e, coverEnvelopingEquiv, coverComplexLieEquiv,
        R.envelopingAdjoint_ι, R.complexAdjoint_tmul, LieEnvelopingEquiv.enveloping_generator,
        LieEnvelopingEquiv.complex_tmul, adjointEnveloping_ι_tmul]
      exact congrArg (fun Y : 𝔤cov => UniversalEnvelopingAlgebra.ι ℂ (a ⊗ₜ[ℝ] Y))
        (R.groupTangentConjugation_cover p hp g X).symm
    | add x y hx hy =>
      simp only [map_add, hx, hy]
  exact AlgHom.congr_fun h z

/-- For an inner-type base, adjoint conjugation on the cover fixes every
element of the transported enveloping center. -/
theorem adjointEnveloping_cover_center (hR : R.IsInnerType) (g : E)
    (z : 𝔘) (hz : z ∈ R.envelopingCenter) :
    letI := R.coverChartedSpace p hp
    letI := R.lieGroup_cover p hp ∞
    letI := R.lieGroup_cover p hp (minSmoothness ℝ 3)
    adjointEnveloping 𝓘R g (R.coverEnvelopingEquiv p hp z) =
      R.coverEnvelopingEquiv p hp z := by
  rw [← R.coverEnvelopingEquiv_adjoint p hp]
  rw [innerTypeEnvelopingCenter 𝔸 G R hR (p g) z hz]

/-- The orbit derivative along a lifted exponential line agrees with the
derived action in the lifted charts. -/
theorem hasDerivAt_coverExp_orbit {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (π : E →* (V →L[ℂ] V)) (v : V) (X : R.lieAlgebra) (t : ℝ) :
    letI := R.coverChartedSpace p hp
    Langlands.Archimedean.IsSmoothVector 𝓘R π v →
    HasDerivAt (fun s : ℝ => π (R.coverExp p (s • X)) v)
      (π (R.coverExp p (t • X)) (Langlands.Archimedean.lieDerivative 𝓘R π X v)) t := by
  let := R.coverChartedSpace p hp
  intro hv
  let γ : ℝ → E := fun s => R.coverExp p (s • X)
  have h₀ : γ 0 = 1 := by simp [γ, R.coverExp_zero p hp]
  have hg (a b : ℝ) : γ (a + b) = γ a * γ b := by
    simp only [γ, ← R.coverOneParameter_apply p hp X]
    exact (R.coverOneParameter p X).map_mul (Multiplicative.ofAdd a) (Multiplicative.ofAdd b)
  apply OneParameterParametrix.hasDerivAt_orbit_of_hasDerivAt_zero π hg
  have hD : HasMFDerivAt 𝓘R 𝓘(ℝ, V) (orbitMap π v) (γ 0)
      (mfderiv 𝓘R 𝓘(ℝ, V) (orbitMap π v) 1) := by
    rw [h₀]
    exact (hv.mdifferentiableAt (by simp)).hasMFDerivAt
  have h := hD.comp 0 (R.hasMFDerivAt_coverExp_smul p hp X)
  rw [hasMFDerivAt_iff_hasFDerivAt] at h
  have h' : HasDerivAt (fun s : ℝ => π (γ s) v)
      (mfderiv 𝓘R 𝓘(ℝ, V) (orbitMap π v) 1 ((1 : ℝ) • X)) 0 :=
    (hasFDerivAt_iff_hasDerivAt (𝕜 := ℝ) (F := V)).mp h
  rwa [one_smul] at h'

end Langlands.RealReductive.RealReductiveGroup

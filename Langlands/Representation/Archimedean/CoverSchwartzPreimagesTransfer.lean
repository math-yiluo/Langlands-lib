import Langlands.Representation.Archimedean.HolomorphicFamilyCasselmanWallachStatement
import Mathlib.Analysis.Calculus.FDeriv.Affine
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-! # Transfer of holomorphic Schwartz preimages along an induced quotient -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Archimedean

open Langlands.Analysis.Meromorphic Langlands.RealReductive MeasureTheory Set
open scoped Manifold

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}
  {Gcov : Type*} [Group Gcov] [TopologicalSpace Gcov] [IsTopologicalGroup Gcov]
  (p : Gcov →* G) (S P : ParabolicPair R)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  (τ : S.coverM p →* (W →L[ℂ] W)) (σ : P.coverM p →* (V →L[ℂ] V))

/-- Data for a split quotient from the normalized family for `S` to that for `P`.
The quotient commutes with compact restrictions and with the absolutely
convergent integrated actions used in the Schwartz preimage conclusion. -/
structure CoverInducedFamilyQuotient where
  parameter : P.ComplexDual →ᴬ[ℂ] S.ComplexDual
  compactIntertwiner : (inducedFamilyCompactAction p S τ).IntertwiningMap
    (inducedFamilyCompactAction p P σ)
  continuous_compactIntertwiner : Continuous compactIntertwiner
  compactSection : InducedFamilyCompactPicture p P σ →L[ℂ] InducedFamilyCompactPicture p S τ
  compactSection_rightInverse : ∀ v, compactIntertwiner (compactSection v) = v
  mapSection (ν : P.ComplexDual) :
    S.inducedSmooth p τ (parameter ν) →ₗ[ℂ] P.inducedSmooth p σ ν
  realizes_mapSection : ∀ {ν : P.ComplexDual} {ξ : S.inducedSmooth p τ (parameter ν)}
    {w : InducedFamilyCompactPicture p S τ},
    RealizesInducedFamilyVector p S τ ξ w →
      RealizesInducedFamilyVector p P σ (mapSection ν ξ) (compactIntertwiner w)
  integrated_mapSection : ∀ [MeasurableSpace Gcov] [BorelSpace Gcov]
    (μ : Measure Gcov), μ.IsHaarMeasure →
    ∀ {ν : P.ComplexDual} {ξ : S.inducedSmooth p τ (parameter ν)}
      {f : CoverSchwartzSpace R p μ} {w : InducedFamilyCompactPicture p S τ},
    IsIntegratedInducedFamilyAction p S τ μ f ξ w →
      IsIntegratedInducedFamilyAction p P σ μ f (mapSection ν ξ) (compactIntertwiner w)

/-- An induced quotient with a fixed continuous linear section in the compact
picture transports holomorphic Schwartz preimages and their compact-finite generator. -/
theorem hasHolomorphicSchwartzPreimages_of_coverInducedFamilyQuotient
    (D : CoverInducedFamilyQuotient p S P τ σ)
    (h : HasHolomorphicSchwartzPreimages p S τ) : HasHolomorphicSchwartzPreimages p P σ := by
  let : MeasurableSpace Gcov := borel Gcov
  let : BorelSpace Gcov := ⟨rfl⟩
  intro μ hμ Q hQ
  obtain ⟨ξ, U, F, hU, hQU, hcont, hhol, hI⟩ :=
    h μ hμ (D.parameter '' Q) (hQ.image D.parameter.continuous)
  refine ⟨FiniteVectors.map D.compactIntertwiner ξ, D.parameter ⁻¹' U,
    fun ν => (F (D.parameter ν)).comp D.compactSection,
    hU.preimage D.parameter.continuous, fun ν hν => hQU ⟨ν, hν, rfl⟩, ?_, ?_, ?_⟩
  · exact hcont.comp'
      ((D.parameter.continuous.comp continuous_fst).prodMk
        (D.compactSection.continuous.comp continuous_snd)).continuousOn
      (fun _ hx => ⟨hx.1, mem_univ _⟩)
  · intro v ℓ
    exact mdifferentiableOn_iff_differentiableOn.2
      ((mdifferentiableOn_iff_differentiableOn.1 (hhol (D.compactSection v) ℓ)).comp
        D.parameter.differentiableOn (fun _ hν => hν))
  · intro ν hν
    obtain ⟨ξν, hξν, haction⟩ := hI (D.parameter ν) hν
    refine ⟨D.mapSection ν ξν, D.realizes_mapSection hξν, fun v => ?_⟩
    simpa only [ContinuousLinearMap.comp_apply, D.compactSection_rightInverse] using
      D.integrated_mapSection μ hμ (haction (D.compactSection v))

end Langlands.Archimedean

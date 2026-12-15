import Langlands.Representation.RealReductive.InducedSplitCentralAction
import Langlands.Representation.RealReductive.SplitAverageTraceProof

/-! # Restriction of entire induced traces to a fixed split character -/

namespace Langlands.RealReductive

open Langlands.LinearLieGroup MeasureTheory
open scoped Manifold ContDiff

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The split action is constant on the affine family of exponents. -/
theorem ParabolicPair.hasSplitCharacter_affine {R : RealReductiveGroup 𝔸 G}
    (P : ParabolicPair R) (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup)
    (hR : R.IsInnerType) (χ : R.splitComponent →* ℂˣ) (ν₀ : P.ComplexDual)
    (hν : ∀ H : R.lieSplitComponent, Complex.exp (ν₀ (P.centralSplitInclusion H)) =
      (χ ⟨R.exp H.val, ⟨H.val, H.property, rfl⟩⟩ : ℂ)⁻¹) (η : P.centralSplitAnnihilator) :
    HasSplitCharacter R (P.normalizedInduction σ (ν₀ + η.val)) χ⁻¹ := by
  rintro ⟨_, X, hX, rfl⟩ x
  let H : R.lieSplitComponent := ⟨X, hX⟩
  have he : (ν₀ + η.val) (P.centralSplitInclusion H) = ν₀ (P.centralSplitInclusion H) := by
    change ν₀ _ + η.val (P.centralSplitInclusion H) = _
    rw [η.property H, add_zero]
  refine (P.normalizedInductionRep_exp_lieSplitComponent σ (ν₀ + η.val) hR H x).trans ?_
  rw [he, hν, MonoidHom.inv_apply, Units.val_inv_eq_inv_val]
  rfl

/-- One compactly supported smooth lift of a covariant test gives the trace
on its entire affine parameter space by restriction of the ordinary trace. -/
theorem inducedTraceSplitTransfer (R : RealReductiveGroup 𝔸 G)
    [mT : MeasurableSpace (⊤ : Subgroup G)] [hT : BorelSpace (⊤ : Subgroup G)]
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup] (hR : R.IsInnerType)
    (P : ParabolicPair R) (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup)
    (h : ∀ (μ : Measure (⊤ : Subgroup G)), μ.IsHaarMeasure →
      ∀ (f : G → ℂ), (letI := moduleNormedRing 𝔸
        letI := moduleNormedAlgebra 𝔸
        letI := R.expChartedSpace
        ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ f) → HasCompactSupport f →
      ∃ t : P.ComplexDual → ℂ, Differentiable ℂ t ∧
        ∀ ν, HasTraceOn (P.normalizedInductionRep σ ν) (⊤ : Subgroup G) μ f (t ν)) :
    (∀ (χ : R.splitComponent →* ℂˣ), Continuous χ →
      ∀ (ν₀ : P.ComplexDual),
        (∀ H : R.lieSplitComponent, Complex.exp (ν₀ (P.centralSplitInclusion H)) =
          (χ ⟨R.exp H.val, ⟨H.val, H.property, rfl⟩⟩ : ℂ)⁻¹) →
      ∀ (μ : Measure R.zeroGroup), μ.IsHaarMeasure →
      ∀ f : TestFunction R χ,
      ∃ t : P.centralSplitAnnihilator → ℂ, Differentiable ℂ t ∧
        ∀ η, HasTraceOn (P.normalizedInductionRep σ (ν₀ + η.val))
          R.zeroGroup μ f (t η)) := by
  intro χ hχ ν₀ hν μ hμ f
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  have hsub : @BorelSpace (⊤ : Subgroup G) _ Subtype.instMeasurableSpace :=
    Subtype.borelSpace _
  have heq : mT = Subtype.instMeasurableSpace :=
    hT.measurable_eq.trans hsub.measurable_eq.symm
  subst heq
  let : MeasurableSpace R.splitComponent := borel _
  let : BorelSpace R.splitComponent := ⟨rfl⟩
  let := R.locallyCompactSpace
  obtain ⟨e, _⟩ := ((splitComponentProduct 𝔸 G R).2.2 hR).1.2
  let : LocallyCompactSpace (R.zeroGroup × R.splitComponent) :=
    e.toHomeomorph.isClosedEmbedding.locallyCompactSpace
  let : LocallyCompactSpace R.splitComponent :=
    (isOpenQuotientMap_snd (X := R.zeroGroup)).locallyCompactSpace
  let μA : Measure R.splitComponent := Measure.haar
  let μG := splitProductMeasure μ μA
  obtain ⟨hG, havg, _⟩ := splitAverageTrace.{u, v, max v w} 𝔸 G R hR μ μA
  obtain ⟨_, hlift, htrace⟩ := havg χ hχ
  obtain ⟨F, hF⟩ := hlift f
  have hopen : IsOpen ((⊤ : Subgroup G) : Set G) := by simp
  have htop : (μG.comap (Subtype.val : (⊤ : Subgroup G) → G)).IsHaarMeasure :=
    Measure.IsHaarMeasure.comap (mH := inferInstance) (f := (⊤ : Subgroup G).subtype)
      μG hopen.isOpenEmbedding_subtypeVal
  obtain ⟨t, ht, htF⟩ := h _ htop F.val F.property.1 F.property.2
  refine ⟨fun η => t (ν₀ + η.val), ht.comp (differentiable_const _ |>.add
    P.centralSplitAnnihilator.subtypeL.differentiable), ?_⟩
  intro η
  rw [← hF]
  exact (htrace _ (P.hasSplitCharacter_affine σ hR χ ν₀ hν η) F _).mp (htF _)

end Langlands.RealReductive

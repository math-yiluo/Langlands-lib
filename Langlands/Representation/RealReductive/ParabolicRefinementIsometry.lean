import Langlands.Representation.RealReductive.ParabolicRefinementContinuous

/-! # The Hilbert-space isometry for parabolic refinement -/

set_option autoImplicit false

noncomputable section

open MeasureTheory

namespace Langlands.RealReductive.ParabolicPair

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R) (Q : ParabolicPair P.zeroLevi)
  (σ : HilbertRepresentation.{v, w} Q.zeroLeviSubgroup) (νQ : Q.ComplexDual) (νP : P.ComplexDual)

local notation "P'" => P.refinement Q
local notation "σ'" => P.refinementCoefficient Q σ
local notation "ν'" => P.parabolicRefinementParameter Q νQ νP
local notation "τ" => Q.normalizedInduction σ νQ
local notation "K" => R.maximalCompact
local notation "K₀" => P.zeroLevi.maximalCompact

private abbrev smoothProfile (F : (P').normalizedInductionSmooth σ' ν') :=
  P.refinementOuterProfile Q ((P').apply_mul_inducing_of_mem_normalizedInductionSmooth σ' ν' F.2)
    (continuous_of_mem_normalizedInductionSmooth F.2)

private theorem smoothProfile_add (F H : (P').normalizedInductionSmooth σ' ν') :
    P.smoothProfile Q σ νQ νP (F + H) =
      P.smoothProfile Q σ νQ νP F + P.smoothProfile Q σ νQ νP H := by
  apply ContinuousMap.ext
  intro k
  apply Subtype.ext
  let e := ContinuousMap.toLp (E := σ.Space) 2 P.zeroLevi.maximalCompactHaar ℂ
  change e (_ : C(K₀, σ.Space)) = e _ + e _
  rw [← map_add]
  exact congrArg e (ContinuousMap.ext fun _ => rfl)

private theorem smoothProfile_smul (c : ℂ) (F : (P').normalizedInductionSmooth σ' ν') :
    P.smoothProfile Q σ νQ νP (c • F) = c • P.smoothProfile Q σ νQ νP F := by
  apply ContinuousMap.ext
  intro k
  apply Subtype.ext
  let e := ContinuousMap.toLp (E := σ.Space) 2 P.zeroLevi.maximalCompactHaar ℂ
  change e (_ : C(K₀, σ.Space)) = c • e _
  rw [← map_smul]
  exact congrArg e (ContinuousMap.ext fun _ => rfl)

/-- The compact-picture vector of the curried smooth section. -/
def refinementSmoothMap :
    (P').normalizedInductionSmooth σ' ν' →ₗ[ℂ] P.normalizedInductionSpace τ νP where
  toFun F := P.compactPictureVector νP (P.isCompactCovariant_refinementOuterProfile Q
    ((P').apply_mul_inducing_of_mem_normalizedInductionSmooth σ' ν' F.2)
    (continuous_of_mem_normalizedInductionSmooth F.2))
  map_add' F H := by
    apply Subtype.ext
    let e := ContinuousMap.toLp (E := Q.normalizedInductionSpace σ νQ) 2
      R.maximalCompactHaar ℂ
    change e (P.smoothProfile Q σ νQ νP (F + H)) =
      e (P.smoothProfile Q σ νQ νP F) + e (P.smoothProfile Q σ νQ νP H)
    exact (congrArg e (P.smoothProfile_add Q σ νQ νP F H)).trans (e.map_add _ _)
  map_smul' c F := by
    apply Subtype.ext
    let e := ContinuousMap.toLp (E := Q.normalizedInductionSpace σ νQ) 2
      R.maximalCompactHaar ℂ
    change e (P.smoothProfile Q σ νQ νP (c • F)) = c • e (P.smoothProfile Q σ νQ νP F)
    exact (congrArg e (P.smoothProfile_smul Q σ νQ νP c F)).trans (e.map_smul _ _)

private theorem norm_refinementSmoothMap (F : (P').normalizedInductionSmooth σ' ν') :
    ‖P.refinementSmoothMap Q σ νQ νP F‖ = ‖(P').normalizedInductionEmbed σ' ν' F‖ :=
  P.norm_refinementOuterProfile Q ((P').apply_mul_inducing_of_mem_normalizedInductionSmooth σ' ν' F.2)
    (continuous_of_mem_normalizedInductionSmooth F.2)

/-- Currying extends from the dense smooth sections to a linear isometry on the Hilbert space. -/
def refinementIsometry :
    (P').normalizedInductionSpace σ' ν' →ₗᵢ[ℂ] P.normalizedInductionSpace τ νP :=
  (P.refinementSmoothMap Q σ νQ νP).extendOfIsometry ((P').denseRange_normalizedInductionEmbed σ' ν')
    (P.norm_refinementSmoothMap Q σ νQ νP)

@[simp]
theorem refinementIsometry_embed (F : (P').normalizedInductionSmooth σ' ν') :
    P.refinementIsometry Q σ νQ νP ((P').normalizedInductionEmbed σ' ν' F) =
      P.refinementSmoothMap Q σ νQ νP F :=
  (P.refinementSmoothMap Q σ νQ νP).extendOfIsometry_eq
    ((P').denseRange_normalizedInductionEmbed σ' ν')
    (P.norm_refinementSmoothMap Q σ νQ νP) F

private theorem refinementSmoothMap_translation (g : G) (F : (P').normalizedInductionSmooth σ' ν') :
    P.refinementSmoothMap Q σ νQ νP ((P').normalizedInductionTranslation σ' ν' g F) =
      P.normalizedInductionRep τ νP g (P.refinementSmoothMap Q σ νQ νP F) := by
  let hf := (P').apply_mul_inducing_of_mem_normalizedInductionSmooth σ' ν' F.2
  let hc := continuous_of_mem_normalizedInductionSmooth F.2
  let hψ := P.isCompactCovariant_refinementOuterProfile Q hf hc
  let F' := (P').normalizedInductionTranslation σ' ν' g F
  let hψ' := P.isCompactCovariant_refinementOuterProfile Q
    ((P').apply_mul_inducing_of_mem_normalizedInductionSmooth σ' ν' F'.2)
    (continuous_of_mem_normalizedInductionSmooth F'.2)
  change _ = P.normalizedInductionRep τ νP g (P.compactPictureVector νP hψ)
  refine Eq.trans ?_ (P.normalizedInductionRep_compactPictureVector (ν := νP) g hψ).symm
  refine P.compactPictureVector_congr ?_ hψ' (P.isCompactCovariant_compactTranslate g hψ)
  apply ContinuousMap.ext
  intro k
  obtain ⟨l, s, h⟩ := P.exists_compact_mul_inducing (g⁻¹ * (k : G))
  change _ = P.compactExtension τ νP (P.refinementOuterProfile Q hf hc) (g⁻¹ * (k : G))
  refine Eq.trans ?_ (compactExtension_eq (ν := νP) hψ h).symm
  refine Eq.trans ?_ (P.refinementCurry_covariant Q hf hc l s)
  refine Eq.trans ?_ (congrArg (P.refinementCurry Q hf hc) h.symm)
  apply Subtype.ext
  exact congrArg (ContinuousMap.toLp 2 P.zeroLevi.maximalCompactHaar ℂ)
    (ContinuousMap.ext fun m => by
      change F.1 (g⁻¹ * ((k : G) * ((m : P.zeroLeviSubgroup) : G))) =
        F.1 ((g⁻¹ * (k : G)) * ((m : P.zeroLeviSubgroup) : G))
      rw [mul_assoc])

/-- Currying intertwines the ambient left translations. -/
theorem refinementIsometry_intertwines (g : G) (F : (P').normalizedInductionSpace σ' ν') :
    P.refinementIsometry Q σ νQ νP ((P').normalizedInductionRep σ' ν' g F) =
      P.normalizedInductionRep τ νP g (P.refinementIsometry Q σ νQ νP F) := by
  let e := P.refinementIsometry Q σ νQ νP
  refine congrFun (((P').denseRange_normalizedInductionEmbed σ' ν').equalizer
    (e.continuous.comp ((P').normalizedInductionRep σ' ν' g).continuous)
    ((P.normalizedInductionRep τ νP g).continuous.comp e.continuous) ?_) F
  funext H
  change e ((P').normalizedInductionRep σ' ν' g ((P').normalizedInductionEmbed σ' ν' H)) =
    P.normalizedInductionRep τ νP g (e ((P').normalizedInductionEmbed σ' ν' H))
  rw [(P').normalizedInductionRep_embed]
  simpa only [e, P.refinementIsometry_embed] using P.refinementSmoothMap_translation Q σ νQ νP g H

end Langlands.RealReductive.ParabolicPair

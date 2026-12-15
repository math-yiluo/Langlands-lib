import Langlands.BaseChange.CyclicInductionRegularExhaustion
import Langlands.BaseChange.CyclicInductionRegularStabilization
import Langlands.BaseChange.CyclicInductionGaloisTraceInvariance
import Langlands.BaseChange.CyclicInductionDeterminantWindow
import Langlands.BaseChange.CyclicInductionCharpoly

/-! # Regular approximations to the difference of orbital integrals -/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis JacquetLanglands Filter _root_.Topology
open Langlands.QuotientIntegration Langlands.TraceFormula
open ConcordanceLocalization (cutoff cutoff_apply support_cutoff)
open scoped Classical

universe u v w w'

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace
attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_totallyDisconnectedSpace
  glMeasurableSpace glBorelSpace

/-- Regular tests whose orbital integrals compute the transfer discrepancy on
    successively larger sets and whose traces converge on every irreducible lift. -/
def CyclicInductionTransferApproximation : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (E : Type v) [Field E] [Algebra F E] [FiniteDimensional F E]
    [TopologicalSpace E] [ValuativeRel E] [IsNonarchimedeanLocalField E] [CharZero E]
    [IsModuleTopology F E] (σ : E ≃ₐ[F] E) (d m : ℕ), IsCyclicAlgebra σ d →
    ∀ (κ : Fˣ →* Circle), κ.ker = LocalClassField.normSubgroup F E →
    ∀ (b : Module.Basis (Fin d) F E) (e₀ : E), e₀ ≠ 0 → σ e₀ = (-1) ^ (m * (d - 1)) * e₀ →
    ∀ δ : GeneralLinear m E, IsRegularSemisimple (restrictionEmbedding b m δ) →
    ∀ (μG : Measure (GeneralLinear (m * d) F)) [μG.IsHaarMeasure]
      (μH : Measure (GeneralLinear m E)) [μH.IsHaarMeasure]
      (φ : SchwartzBruhat (GeneralLinear (m * d) F)) (f : SchwartzBruhat (GeneralLinear m E)),
    ∃ (U : ℕ → Set (GeneralLinear m E)) (g : ℕ → SchwartzBruhat (GeneralLinear m E)),
      (∀ j, IsClopen (U j)) ∧ Monotone U ∧
      (⋃ j, U j) = {x | IsRegularSemisimple (restrictionEmbedding b m x)} ∧
      (∀ j, IsRegularSupported (g j)) ∧
      (∀ j x, x ∉ U j → ∀ (μT : Measure (glCentralizer x)) [μT.IsHaarMeasure]
        [μT.IsMulRightInvariant] (ν : Measure (LeftQuotient (glCentralizer x))),
        IsCompatible (glCentralizer x) μH μT ν →
        orbitalIntegral x ν (g j) = 0) ∧
      (∀ j x, x ∈ U j → ∀ (μT : Measure (glCentralizer x)) [μT.IsHaarMeasure] [μT.IsMulRightInvariant]
        (μT' : Measure (glCentralizer (restrictionEmbedding b m x))) [μT'.IsHaarMeasure]
        [μT'.IsMulRightInvariant] (ν : Measure (LeftQuotient (glCentralizer x)))
        (ν' : Measure (LeftQuotient (glCentralizer (restrictionEmbedding b m x)))),
        IsCompatible (glCentralizer x) μH μT ν →
        IsCompatible (glCentralizer (restrictionEmbedding b m x)) μG μT' ν' →
        Measure.map (fun t : glCentralizer x => restrictionEmbedding b m (t : GeneralLinear m E)) μT =
          Measure.map (fun t : glCentralizer (restrictionEmbedding b m x) =>
            (t : GeneralLinear (m * d) F)) μT' →
        orbitalIntegral x ν (g j) = inductionTransferFactor b κ σ e₀ x *
          kappaOrbitalIntegral κ (restrictionEmbedding b m x) ν' φ - orbitalIntegral x ν f) ∧
      (∀ {V : Type w} [AddCommGroup V] [Module ℂ V] {W : Type w'} [AddCommGroup W] [Module ℂ W]
        {τ : Representation ℂ (GeneralLinear m E) W} {hτ : IsAdmissible τ}
        {π : Representation ℂ (GeneralLinear (m * d) F) V} {hπ : IsAdmissible π}
        {A : Module.End ℂ V} {c : ℂ}, π.IsIrreducible → IsKappaLift b κ σ e₀ τ hτ π hπ A c →
        τ.IsIrreducible → Tendsto (fun j => c * Character.distribution μH τ hτ (g j)) atTop
          (𝓝 (twistedDistribution μG π hπ A φ - c * Character.distribution μH τ hτ f)))

theorem cyclicInductionTransferApproximation : CyclicInductionTransferApproximation.{u,v,w,w'} := by
  intro F _ _ _ _ _ E _ _ _ _ _ _ _ _ σ d m hσ κ hκ b e₀ he₀ heig δ hδ μG _ μH _ φ f
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.t2Space E
  have hc : Continuous (restrictionEmbedding b m) := (isClosedEmbedding_restrictionEmbedding b).continuous
  obtain ⟨B,hB,hmono,hreg,hinv⟩ := cyclicInductionRegularExhaustion F (m*d)
  let U (j : ℕ) := restrictionEmbedding b m ⁻¹' B j
  have hU (j : ℕ) : IsClopen (U j) := (hB j).preimage hc
  have hregU : (⋃ j, U j) = {x | IsRegularSemisimple (restrictionEmbedding b m x)} := by
    rw [show (⋃ j, U j) = restrictionEmbedding b m ⁻¹' (⋃ j, B j) from (Set.preimage_iUnion).symm,
      hreg]
    rfl
  have hr (j) (x) (hx : x ∈ U j) : IsRegularSemisimple (restrictionEmbedding b m x) :=
    show x ∈ {x | IsRegularSemisimple (restrictionEmbedding b m x)} from
      hregU ▸ Set.mem_iUnion.mpr ⟨j,hx⟩
  have hrφ (j) : IsRegularSupported (cutoff (hB j) φ) := by
    intro x hx
    change x ∈ Function.support (cutoff (hB j) φ) at hx
    rw [support_cutoff] at hx
    exact show x ∈ {x | IsRegularSemisimple x} from hreg ▸ Set.mem_iUnion.mpr ⟨j,hx.2⟩
  choose t hrt ht using fun j => (cyclicInductionRegularTransfer F E σ d m hσ κ hκ b e₀ he₀ heig
    μG μH).1 _ (hrφ j)
  let s (j : ℕ) := cutoff (hU j) f
  let g (j : ℕ) := t j - s j
  have hrg (j x) (hx : g j x ≠ 0) : IsRegularSemisimple (restrictionEmbedding b m x) := by
    by_cases hx' : x ∈ U j
    · exact hr j x hx'
    apply hrt j x
    intro h
    apply hx
    change t j x - cutoff (hU j) f x = 0
    rw [h, cutoff_apply, ite_eq_right hx', sub_zero]
  have hformula (j x) (hx : IsRegularSemisimple (restrictionEmbedding b m x))
      (μT : Measure (glCentralizer x)) [μT.IsHaarMeasure] [μT.IsMulRightInvariant]
      (μT' : Measure (glCentralizer (restrictionEmbedding b m x))) [μT'.IsHaarMeasure]
      [μT'.IsMulRightInvariant] (ν : Measure (LeftQuotient (glCentralizer x)))
      (ν' : Measure (LeftQuotient (glCentralizer (restrictionEmbedding b m x))))
      (hν : IsCompatible (glCentralizer x) μH μT ν)
      (hν' : IsCompatible (glCentralizer (restrictionEmbedding b m x)) μG μT' ν')
      (hm : Measure.map (fun t : glCentralizer x => restrictionEmbedding b m (t : GeneralLinear m E)) μT =
        Measure.map (fun t : glCentralizer (restrictionEmbedding b m x) =>
          (t : GeneralLinear (m * d) F)) μT') :
      orbitalIntegral x ν (g j) = (if x ∈ U j then 1 else 0 : ℂ) *
        (inductionTransferFactor b κ σ e₀ x * kappaOrbitalIntegral κ (restrictionEmbedding b m x) ν' φ -
        orbitalIntegral x ν f) := by
    have : ν.Regular := hν.regular
    let a : ℂ := if x ∈ U j then 1 else 0
    have hs : orbitalIntegral x ν (s j) = a * orbitalIntegral x ν f := by
      apply orbitalIntegral_congr_conj_mul
      intro y
      simp only [s, cutoff_apply, a, U, Set.mem_preimage, map_mul, map_inv, hinv]
      split <;> simp
    have hφ : kappaOrbitalIntegral κ (restrictionEmbedding b m x) ν' (cutoff (hB j) φ) =
        a * kappaOrbitalIntegral κ (restrictionEmbedding b m x) ν' φ := by
      apply kappaOrbitalIntegral_congr_conj_mul
      intro y
      simp only [cutoff_apply, a, U, Set.mem_preimage, hinv]
      split <;> simp
    have hsub : orbitalIntegral x ν (g j) = orbitalIntegral x ν (t j) - orbitalIntegral x ν (s j) := by
      simpa only [one_mul] using orbitalIntegral_translate_sub x
        (isRegularSemisimple_of_restrictionEmbedding hσ b hx) ν (t j) (s j) 1
    rw [hsub, ← ht j x hx μT μT' ν ν' hν hν' hm, hs, hφ, mul_sub, mul_left_comm]
  refine ⟨U,g,hU,fun _ _ h => Set.preimage_mono (hmono h),hregU,
    fun j x hx => isRegularSemisimple_of_restrictionEmbedding hσ b (hrg j x hx),?_,?_,?_⟩
  · intro j x hj μT _ _ ν hν
    by_cases hx : IsRegularSemisimple (restrictionEmbedding b m x)
    · obtain ⟨μT',_,_,ν',hν',hm⟩ := exists_restrictionCentralizer_measures b μG x hx μT
      rw [hformula j x hx μT μT' ν ν' hν hν' hm, ite_eq_right hj, zero_mul]
    apply orbitalIntegral_eq_zero_of_orbit
    intro y
    by_contra h
    have hh := hrg j _ h
    rw [map_mul, map_mul, map_inv, isRegularSemisimple_conj_iff] at hh
    exact hx hh
  · intro j x hj μT _ _ μT' _ _ ν ν' hν hν' hm
    rw [hformula j x (hr j x hj) μT μT' ν ν' hν hν' hm, ite_eq_left hj, one_mul]
  · intro V _ _ W _ _ τ hτ π hπ A c hirr hl hτi
    have h₁ := tendsto_kappaLift_cutoff_traces hirr hl hB hmono hreg φ t hrt ht
    have h₂ := tendsto_restriction_cutoff_traces b δ hδ τ hτ hτi μH hB hmono hreg f hc
    simpa only [g, s, map_sub, mul_sub] using h₁.sub (h₂.const_mul c)

end Langlands.BaseChange

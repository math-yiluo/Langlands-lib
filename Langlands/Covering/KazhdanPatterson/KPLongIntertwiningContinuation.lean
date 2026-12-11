import Langlands.Covering.KazhdanPatterson.KPEisensteinContinuationStatement
import Langlands.Covering.KazhdanPatterson.KPEisensteinChamberGluing

/-!
# Continuation of the longest intertwining integral

The chamber identity and a common open dense domain of holomorphy suffice to use the
longest intertwining integral in the comparison with the exceptional Eisenstein residue.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter _root_.MeasureTheory NumberField Langlands.Global Langlands.GeneralLinear
open Langlands.Covering.GenuineAutomorphic Langlands.Analysis.Meromorphic
open NormalizedTwoCocycle.Extension (projection)
open scoped Manifold

attribute [local instance] trivialCoefficientAction

universe u w

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (ε : A →* ℂˣ) (μ : @Measure (Adeles K) (borel (Adeles K)))

/-- For each inducing character and real exponent, the normalized longest intertwining integral
has a meromorphic continuation with a common holomorphy domain for all sections and evaluations.
On the dominant chamber, multiplying by the height character recovers the integral. -/
def KPLongIntertwiningContinuationProperties : Prop :=
  ∀ (ω : kpPowerCenterPreimage D c →* ℂˣ) (l : Fin r → ℝ),
    IsKPEisensteinCharacter D c σ ε ω → IsKPEisensteinExponent D c ω l →
    ∃ (Iw : (Fin r → ℂ) → (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ)
      (U : Set (Fin r → ℂ)),
      (∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
        ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω,
        ∀ F : (Fin r → ℂ) → D.cocycle.Extension → ℂ,
          IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F →
          ∀ (g : D.cocycle.Extension) (t : Fin r → Ideles K),
            IsBorelIwasawaDiagonal (kpNumberFieldAdelicProjection D g) t →
            letI := D.adelicTopology
            borelIntertwiningIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ
                Fin.revPerm (F ν) g =
              borelHeightCharacter (fun i => ν (Fin.rev i)) t * Iw ν f g) ∧
      ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω, ∀ g : D.cocycle.Extension,
        IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Iw ν f g) U

/-- The general continuation gives the required chamber identity and meromorphy at `Fin.revPerm`. -/
theorem kpLongIntertwiningContinuationProperties_of_continuation
    (hC : KPEisensteinContinuationProperties D c hOpen hπ hA σ hσ ε μ) :
    KPLongIntertwiningContinuationProperties D c hOpen hπ hA σ hσ ε μ := by
  intro ω l hω hl
  obtain ⟨_, Mw, U, h⟩ := hC
  obtain ⟨hchamber, hmer, -⟩ := h ω l hω hl
  refine ⟨Mw Fin.revPerm ω, U ω, ?_, fun f hf g => (hmer f hf g).2 Fin.revPerm⟩
  intro ν hν f hf F hF g t ht
  simpa only [Equiv.Perm.inv_def, Fin.revPerm_symm, Fin.revPerm_apply] using
    (hchamber ν hν f hf F hF).2 Fin.revPerm g t ht

/-- A normalized meromorphic continuation from sufficiently regular parameters can be glued
to the integral throughout the dominant chamber, retaining a common domain for all sections. -/
theorem kpLongIntertwiningContinuationProperties_of_meromorphicContinuation [Finite A]
    (hμ : IsCovolumeOneAdeleHaar μ)
    (hM : letI := D.adelicTopology
      ∀ (ω : kpPowerCenterPreimage D c →* ℂˣ) (l : Fin r → ℝ),
        IsKPEisensteinCharacter D c σ ε ω → IsKPEisensteinExponent D c ω l →
        ∃ (M : (D.cocycle.Extension → ℂ) → (Fin r → ℂ) → D.cocycle.Extension → ℂ)
          (U : Set (Fin r → ℂ)),
          ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω,
            (∀ g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => M f ν g) U) ∧
            IsKPIntertwiningContinuation (kpNumberFieldAdelicProjection D)
              (borelIntertwiningIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ
                Fin.revPerm) Fin.revPerm f (M f)) :
    KPLongIntertwiningContinuationProperties D c hOpen hπ hA σ hσ ε μ := by
  intro ω l hω hl
  obtain ⟨M, U, hM⟩ := hM ω l hω hl
  let F₀ := flatBorelFamily (kpNumberFieldAdelicProjection D)
  let Iw ν f := kpChamberGlue l
    (fun s => kpNormalizedIntertwining D hOpen hπ hA σ hσ μ Fin.revPerm (F₀ f s) s) (M f) ν
  refine ⟨Iw, U ∪ kpEisensteinConvergenceSet l, ?_, ?_⟩
  · intro ν hν f _ F hF g t ht
    have hν' : ν ∈ kpEisensteinConvergenceSet l := hν
    rw [hF.eq_flatBorelFamily, show Iw ν f = _ from kpChamberGlue_of_mem _ _ _ hν']
    simpa only [F₀, Equiv.Perm.inv_def, Fin.revPerm_symm, Fin.revPerm_apply] using
      borelIntertwiningIntegral_eq_mul_kpNormalizedIntertwining D hOpen hπ hA σ hσ μ
        Fin.revPerm (F₀ f ν) ν ht
  · intro f hf g
    exact (isMeromorphicOn_kpChamberGlue_kpNormalizedIntertwining D c hOpen hπ hA σ hσ μ hμ
      hω hl hf (isFlatBorelFamily_flatBorelFamily _ f) Fin.revPerm
      (hM f hf).2 (hM f hf).1).2 g

end Langlands.KazhdanPatterson

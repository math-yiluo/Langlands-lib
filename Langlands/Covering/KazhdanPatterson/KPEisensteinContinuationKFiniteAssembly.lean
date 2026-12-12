import Langlands.Covering.KazhdanPatterson.KPEisensteinContinuationKFiniteStatement
import Langlands.Covering.KazhdanPatterson.KPEisensteinContinuationAssembly

/-!
# Assembling the continuation on archimedean compact-finite sections

The chamber gluing works pointwise on sections. In the functional equations we use the
compact-finiteness of the continued intertwining values to apply the identities on the
conjugate section space. No operation on an arbitrary smooth vector is needed.
-/

noncomputable section

universe u w

open Set Filter MeasureTheory
open scoped Manifold

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.GeneralLinear NumberField
open Langlands.Covering.GenuineAutomorphic Langlands.Analysis.Meromorphic
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (ε : A →* ℂˣ) (μ : @Measure (Adeles K) (borel (Adeles K)))

local notation "W" => Equiv.Perm (Fin r)
local notation "E" => D.cocycle.Extension
local notation "Ω" => (kpPowerCenterPreimage D c →* ℂˣ)
local notation "χ" => kpEisensteinWeylCharacter D c σ hσ
local notation "p" => kpNumberFieldAdelicProjection D

open Langlands.Covering.CentralCover (IsInfiniteSubgroupFinite)

/-- The archimedean compact-finite vectors in the space of sections for `ω`. -/
def kpEisensteinKFiniteSections (ω : Ω) : Set (E → ℂ) :=
  {f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω |
    IsInfiniteSubgroupFinite (kpCoverProjection D) (kpArchimedeanCompact K r) f}

local notation "S" => kpEisensteinKFiniteSections D c hOpen hπ hA σ hσ

theorem zero_mem_kpEisensteinKFiniteSections (ω : Ω) : (0 : E → ℂ) ∈ S ω := by
  refine ⟨(kpEisensteinSections D c σ hOpen hπ hA hσ ω).zero_mem, ?_⟩
  unfold IsInfiniteSubgroupFinite
  change FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun _ :
    Langlands.Covering.CentralCover.infiniteSubgroupPreimage (kpCoverProjection D)
      (kpArchimedeanCompact K r) => (0 : E → ℂ)))
  rw [Set.range_const, Submodule.span_zero_singleton]
  infer_instance

/-- Chamber gluing and intersection of the finitely many Weyl domains assemble the continuations
and identities on compact-finite vectors. The given intertwining operators must map into the
restricted conjugate space on their domains. -/
theorem kpEisensteinContinuationKFiniteProperties_of_continuations [Finite A]
    (hμ : IsCovolumeOneAdeleHaar μ)
    (hE : ∀ (ω : Ω) (l : Fin r → ℝ),
      IsKPEisensteinCharacter D c σ ε ω → IsKPEisensteinExponent D c ω l →
      ∃ (Eis : (E → ℂ) → (Fin r → ℂ) → E → ℂ) (U : Set (Fin r → ℂ)),
        ∀ f ∈ S ω, IsKPEisensteinContinuation p (kpEisensteinSeries D σ) f (Eis f) ∧
          ∀ g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Eis f ν g) U)
    (hM : letI := D.adelicTopology
      ∀ (ω : Ω) (l : Fin r → ℝ),
      IsKPEisensteinCharacter D c σ ε ω → IsKPEisensteinExponent D c ω l →
      ∀ (w : W) (ω₁ : Ω), IsConjugateCharacter (σ (GroupScheme.GeneralLinear.permGL K w)) ω ω₁ →
      ∃ (Mw : (E → ℂ) → (Fin r → ℂ) → E → ℂ) (U : Set (Fin r → ℂ)),
        ∀ f ∈ S ω, (∀ g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Mw f ν g) U) ∧
          (∀ ν ∈ U, Mw f ν ∈ S ω₁) ∧
          IsKPIntertwiningContinuation p
            (borelIntertwiningIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ w)
            w f (Mw f))
    (hFE : letI := D.adelicTopology
      ∀ (ω : Ω) (l : Fin r → ℝ),
      IsKPEisensteinCharacter D c σ ε ω → IsKPEisensteinExponent D c ω l →
      ∀ (w : W) (ω₁ : Ω), IsConjugateCharacter (σ (GroupScheme.GeneralLinear.permGL K w)) ω ω₁ →
      ∀ f ∈ S ω,
      ∀ (EP : (Fin r → ℂ) → E → ℂ) (DP : Set (Fin r → ℂ)),
        (∀ g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => EP ν g) DP) →
        IsKPEisensteinContinuation p (kpEisensteinSeries D σ) f EP →
      ∀ (M' : (Fin r → ℂ) → E → ℂ) (DM : Set (Fin r → ℂ)),
        (∀ g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => M' ν g) DM) →
        (∀ ν ∈ DM, M' ν ∈ S ω₁) →
        IsKPIntertwiningContinuation p
          (borelIntertwiningIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ w)
          w f M' →
      ∀ (EQ : (E → ℂ) → (Fin r → ℂ) → E → ℂ) (DQ : Set (Fin r → ℂ)),
        (∀ h ∈ S ω₁, ∀ g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => EQ h ν g) DQ) →
        (∀ h ∈ S ω₁, IsKPEisensteinContinuation p (kpEisensteinSeries D σ) h (EQ h)) →
      ∀ ν ∈ DP ∩ DM, kpWeylParameter w ν ∈ DQ → EP ν = EQ (M' ν) (kpWeylParameter w ν))
    (hCoc : letI := D.adelicTopology
      ∀ (ω : Ω) (l : Fin r → ℝ),
      IsKPEisensteinCharacter D c σ ε ω → IsKPEisensteinExponent D c ω l →
      ∀ (w : W) (ω₁ : Ω), IsConjugateCharacter (σ (GroupScheme.GeneralLinear.permGL K w)) ω ω₁ →
      ∀ w' : W,
      ∀ f ∈ S ω,
      ∀ (M₁ : (Fin r → ℂ) → E → ℂ) (D₁ : Set (Fin r → ℂ)),
        (∀ g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => M₁ ν g) D₁) →
        (∀ ν ∈ D₁, M₁ ν ∈ S ω₁) →
        IsKPIntertwiningContinuation p
          (borelIntertwiningIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ w)
          w f M₁ →
      ∀ (M₂ : (Fin r → ℂ) → E → ℂ) (D₂ : Set (Fin r → ℂ)),
        (∀ g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => M₂ ν g) D₂) →
        IsKPIntertwiningContinuation p
          (borelIntertwiningIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ
            (w' * w)) (w' * w) f M₂ →
      ∀ (MQ : (E → ℂ) → (Fin r → ℂ) → E → ℂ) (DQ : Set (Fin r → ℂ)),
        (∀ h ∈ S ω₁, ∀ g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => MQ h ν g) DQ) →
        (∀ h ∈ S ω₁, IsKPIntertwiningContinuation p
          (borelIntertwiningIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ w')
          w' h (MQ h)) →
      ∀ ν ∈ D₁ ∩ D₂, kpWeylParameter w ν ∈ DQ → M₂ ν = MQ (M₁ ν) (kpWeylParameter w ν)) :
    KPEisensteinContinuationKFiniteProperties D c hOpen hπ hA σ hσ ε μ := by
  classical
  choose! EisC UE hEspec using hE
  choose! MC UM hMspec using hM
  have hlOf : ∀ (ω : Ω) (l : Fin r → ℝ), IsKPEisensteinExponent D c ω l →
      kpEisensteinRealExponent D c ω = l :=
    fun _ _ hl => kpEisensteinRealExponent_eq D c hl
  let F : (E → ℂ) → (Fin r → ℂ) → E → ℂ := fun f => flatBorelFamily p f
  have hF : ∀ f, IsFlatBorelFamily p f (F f) := fun f => isFlatBorelFamily_flatBorelFamily p f
  let Eis : Ω → (Fin r → ℂ) → (E → ℂ) → E → ℂ :=
    kpContinuedEisensteinSeries D c σ (fun ω => EisC ω (kpEisensteinRealExponent D c ω))
  let Mw : W → Ω → (Fin r → ℂ) → (E → ℂ) → E → ℂ :=
    kpContinuedIntertwining D c hOpen hπ hA σ hσ μ
      (fun w ω => MC ω (kpEisensteinRealExponent D c ω) w (χ w ω))
  let U : Ω → Set (Fin r → ℂ) := fun ω =>
    UE ω (kpEisensteinRealExponent D c ω) ∩
      ⋂ w : W, UM ω (kpEisensteinRealExponent D c ω) w (χ w ω)
  have hconj : ∀ (w : W) (ω : Ω),
      IsConjugateCharacter (σ (GroupScheme.GeneralLinear.permGL K w)) ω (χ w ω) :=
    fun w ω => (isConjugateCharacter_iff_kpEisensteinWeylCharacter D c σ hσ w ω _).mpr rfl
  -- glued families agree with the chosen continuations on their domains
  have hEisEq : ∀ (ω : Ω) (l : Fin r → ℝ), IsKPEisensteinCharacter D c σ ε ω →
      IsKPEisensteinExponent D c ω l → ∀ f ∈ S ω, ∀ ν ∈ UE ω l, Eis ω ν f = EisC ω l f ν := by
    intro ω l hω hl f hf ν hν
    have hl' := hlOf ω l hl
    simp only [Eis, kpContinuedEisensteinSeries, hl']
    exact (isMeromorphicOn_kpChamberGlue_kpEisensteinSeries D c hOpen hπ hA σ hσ hω hl hf.1 (hF f)
      (hEspec ω l hω hl f hf).1 (hEspec ω l hω hl f hf).2).1 ν hν
  have hMwEq : ∀ (ω : Ω) (l : Fin r → ℝ), IsKPEisensteinCharacter D c σ ε ω →
      IsKPEisensteinExponent D c ω l → ∀ (w : W), ∀ f ∈ S ω, ∀ ν ∈ UM ω l w (χ w ω),
      Mw w ω ν f = MC ω l w (χ w ω) f ν := by
    intro ω l hω hl w f hf ν hν
    have hl' := hlOf ω l hl
    simp only [Mw, kpContinuedIntertwining, hl']
    have hs := hMspec ω l hω hl w (χ w ω) (hconj w ω) f hf
    exact (isMeromorphicOn_kpChamberGlue_kpNormalizedIntertwining D c hOpen hπ hA σ hσ μ hμ hω hl
      hf.1 (hF f) w hs.2.2 hs.1).1 ν hν
  refine ⟨Eis, Mw, U, fun ω l hω hl => ?_⟩
  have hl' := hlOf ω l hl
  -- `U ω` is open and dense
  have hzero := zero_mem_kpEisensteinKFiniteSections D c hOpen hπ hA σ hσ ω
  have hUE : IsOpen (UE ω l) ∧ Dense (UE ω l) := by
    have h := (hEspec ω l hω hl 0 hzero).2 1
    exact ⟨h.1, h.2.1⟩
  have hUM : ∀ w : W, IsOpen (UM ω l w (χ w ω)) ∧ Dense (UM ω l w (χ w ω)) := by
    intro w
    have h := (hMspec ω l hω hl w (χ w ω) (hconj w ω) 0 hzero).1 1
    exact ⟨h.1, h.2.1⟩
  have hUo : IsOpen (U ω) := by
    simp only [U, hl']
    exact hUE.1.inter (isOpen_iInter_of_finite fun w => (hUM w).1)
  have hUd : Dense (U ω) := by
    simp only [U, hl']
    exact hUE.2.inter_of_isOpen_left
      (dense_iInter_of_isOpen (fun w => (hUM w).1) fun w => (hUM w).2) hUE.1
  have hUsubE : U ω ⊆ UE ω l := by
    simp only [U, hl']
    exact inter_subset_left
  have hUsubM : ∀ w : W, U ω ⊆ UM ω l w (χ w ω) := by
    intro w
    simp only [U, hl']
    exact inter_subset_right.trans (iInter_subset _ w)
  refine ⟨?_, ?_, ?_⟩
  · -- the chamber
    intro ν hν f hf G hG
    have hG' : G = F f := hG.eq_flatBorelFamily
    subst hG'
    have hνC : ν ∈ kpEisensteinConvergenceSet (kpEisensteinRealExponent D c ω) := by
      rw [hl']
      exact hν
    refine ⟨kpChamberGlue_of_mem _ _ _ hνC, fun w g t ht => ?_⟩
    simp only [Mw, kpContinuedIntertwining]
    rw [kpChamberGlue_of_mem _ _ _ hνC]
    exact borelIntertwiningIntegral_eq_mul_kpNormalizedIntertwining D hOpen hπ hA σ hσ μ w _ ν ht
  · -- meromorphy
    intro f hf g
    have hEg := (isMeromorphicOn_kpChamberGlue_kpEisensteinSeries D c hOpen hπ hA σ hσ hω hl hf.1
      (hF f) (hEspec ω l hω hl f hf).1 (hEspec ω l hω hl f hf).2).2 g
    refine ⟨?_, fun w => ?_⟩
    · have h := hEg.restrict_domain hUo hUd (hUsubE.trans subset_union_left)
      simpa only [Eis, kpContinuedEisensteinSeries, hl'] using h
    · have hs := hMspec ω l hω hl w (χ w ω) (hconj w ω) f hf
      have hMg := (isMeromorphicOn_kpChamberGlue_kpNormalizedIntertwining D c hOpen hπ hA σ hσ μ
        hμ hω hl hf.1 (hF f) w hs.2.2 hs.1).2 g
      have h := hMg.restrict_domain hUo hUd ((hUsubM w).trans subset_union_left)
      simpa only [Mw, kpContinuedIntertwining, hl'] using h
  · -- sections, functional equation and cocycle relation
    intro w ω₁ hw f hf
    have heq := (isConjugateCharacter_iff_kpEisensteinWeylCharacter D c σ hσ w ω ω₁).mp hw
    subst heq
    have hω₁ := IsKPEisensteinCharacter.weyl D c σ hσ hOpen hω w
    have hl₁ := IsKPEisensteinExponent.weyl D c σ hσ hl w
    set l₁ : Fin r → ℝ := fun i => l (w⁻¹ i) with hl₁def
    have hl₁' := hlOf (χ w ω) l₁ hl₁
    have hsw := hMspec ω l hω hl w (χ w ω) (hconj w ω) f hf
    have hsec : ∀ ν ∈ U ω, Mw w ω ν f = MC ω l w (χ w ω) f ν ∧
        MC ω l w (χ w ω) f ν ∈ S (χ w ω) := fun ν hν =>
      ⟨hMwEq ω l hω hl w f hf ν (hUsubM w hν), hsw.2.1 ν (hUsubM w hν)⟩
    refine ⟨fun ν hν => (hsec ν hν).1 ▸ (hsec ν hν).2, fun ν hν hwν => ?_⟩
    have hwν' : kpWeylParameter w ν ∈ U (χ w ω) := hwν
    have hU₁E : U (χ w ω) ⊆ UE (χ w ω) l₁ := by
      simp only [U, hl₁']
      exact inter_subset_left
    have hU₁M : ∀ u : W, U (χ w ω) ⊆ UM (χ w ω) l₁ u (χ u (χ w ω)) := by
      intro u
      simp only [U, hl₁']
      exact inter_subset_right.trans (iInter_subset _ u)
    obtain ⟨hMeq, hMmem⟩ := hsec ν hν
    refine ⟨?_, fun w' => ?_⟩
    · show Eis ω ν f = Eis (χ w ω) (kpWeylParameter w ν) (Mw w ω ν f)
      rw [hEisEq ω l hω hl f hf ν (hUsubE hν), hMeq,
        hEisEq (χ w ω) l₁ hω₁ hl₁ _ hMmem _ (hU₁E hwν')]
      exact hFE ω l hω hl w (χ w ω) (hconj w ω) f hf (EisC ω l f) (UE ω l)
        (hEspec ω l hω hl f hf).2 (hEspec ω l hω hl f hf).1 (MC ω l w (χ w ω) f)
        (UM ω l w (χ w ω)) hsw.1 hsw.2.1 hsw.2.2 (EisC (χ w ω) l₁) (UE (χ w ω) l₁)
        (fun h hh => (hEspec (χ w ω) l₁ hω₁ hl₁ h hh).2)
        (fun h hh => (hEspec (χ w ω) l₁ hω₁ hl₁ h hh).1) ν ⟨hUsubE hν, hUsubM w hν⟩
        (hU₁E hwν')
    · have hsww := hMspec ω l hω hl (w' * w) (χ (w' * w) ω) (hconj (w' * w) ω) f hf
      show Mw (w' * w) ω ν f = Mw w' (χ w ω) (kpWeylParameter w ν) (Mw w ω ν f)
      rw [hMwEq ω l hω hl (w' * w) f hf ν (hUsubM (w' * w) hν), hMeq,
        hMwEq (χ w ω) l₁ hω₁ hl₁ w' _ hMmem _ (hU₁M w' hwν')]
      exact hCoc ω l hω hl w (χ w ω) (hconj w ω) w' f hf (MC ω l w (χ w ω) f)
        (UM ω l w (χ w ω)) hsw.1 hsw.2.1 hsw.2.2 (MC ω l (w' * w) (χ (w' * w) ω) f)
        (UM ω l (w' * w) (χ (w' * w) ω)) hsww.1 hsww.2.2
        (MC (χ w ω) l₁ w' (χ w' (χ w ω))) (UM (χ w ω) l₁ w' (χ w' (χ w ω)))
        (fun h hh => (hMspec (χ w ω) l₁ hω₁ hl₁ w' _ (hconj w' (χ w ω)) h hh).1)
        (fun h hh => (hMspec (χ w ω) l₁ hω₁ hl₁ w' _ (hconj w' (χ w ω)) h hh).2.2)
        ν ⟨hUsubM w hν, hUsubM (w' * w) hν⟩ (hU₁M w' hwν')

end Langlands.KazhdanPatterson

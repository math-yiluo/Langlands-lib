import Langlands.Covering.KazhdanPatterson.KPEisensteinChamberGluing
import Langlands.Covering.KazhdanPatterson.KPEisensteinWeylParameters
import Langlands.Covering.KazhdanPatterson.KPEisensteinTwist

/-!
# Assembling the continuation of the Kazhdan–Patterson Eisenstein series

For a cover of `GL_r(𝔸_K)` given by restricted-product cocycle data with a finite coefficient group
killed by `n`, a lift `σ` of the rational points and a Haar measure `μ` on `𝔸_K` of covolume one,
`kpEisensteinContinuationProperties_of_smoothSections` derives
`KPEisensteinContinuationProperties` (the first part of Theorem II.1.3 of Kazhdan and Patterson)
from four assertions in the form of Bernstein–Lapid, Theorem 2.3, for all sections `𝓕₀(ω)`:

* (1) for each admissible `ω` there are continuations `E'(f)` of the Eisenstein series of the flat
  families through the sections `f ∈ 𝓕₀(ω)`, equal to the series for `Re ν` sufficiently regular
  and meromorphic with one domain for all sections;
* (3) for each such `ω`, each permutation `w` and the conjugate character `ω₁`, continuations
  `M'(f)` of the intertwining integrals `M(w, ν) f`, meromorphic with one domain, with values in
  `𝓕₀(ω₁)` on that domain;
* (4) the functional equation `E'(f)(ν) = E'_{ω₁}(M'(f)(ν))(wν)` for any such continuations, at
  the parameters where they are regular;
* (5) the cocycle relation `M'_{w'w}(f)(ν) = M'_{w'}(M'_w(f)(ν))(wν)` for any such continuations,
  at the parameters where they are regular.

The continued series and operators of the conclusion are `kpContinuedEisensteinSeries` and
`kpContinuedIntertwining`: the convergent series and the normalized intertwining integrals
`kpNormalizedIntertwining` on the chamber `kpEisensteinConvergenceSet λ` of the real exponent
`λ = kpEisensteinRealExponent D c ω` of `ω`, and the chosen continuations elsewhere
(`kpChamberGlue`); the module `KPEisensteinChamberGluing` shows that they are meromorphic and
agree with the continuations on their domains. The domain `U ω` is the intersection of the domains of `E'` and of
the `M'` for all `w`.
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
local notation "S" => kpEisensteinSections D c σ hOpen hπ hA hσ
local notation "p" => kpNumberFieldAdelicProjection D

open Classical in
/-- The real exponent of a quasicharacter `ω`: the `l` with `IsKPEisensteinExponent D c ω l` if
there is one (it is unique by `IsKPEisensteinExponent.unique`), and `0` otherwise. -/
def kpEisensteinRealExponent (ω : Ω) : Fin r → ℝ :=
  if h : ∃ l, IsKPEisensteinExponent D c ω l then h.choose else 0

omit [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension] in
theorem kpEisensteinRealExponent_eq {ω : Ω} {l : Fin r → ℝ} (hl : IsKPEisensteinExponent D c ω l) :
    kpEisensteinRealExponent D c ω = l := by
  have h : ∃ l, IsKPEisensteinExponent D c ω l := ⟨l, hl⟩
  simp only [kpEisensteinRealExponent, h, ↓reduceDIte]
  exact IsKPEisensteinExponent.unique D c h.choose_spec hl

/-- The continued Eisenstein series glued from a family `EisC ω f` of continuations: the
convergent series `E(·, F ν)` of the flat family `F` through `f` for `ν` in the chamber
`kpEisensteinConvergenceSet` of the real exponent of `ω`, and `EisC ω f ν` elsewhere. -/
def kpContinuedEisensteinSeries (EisC : Ω → (E → ℂ) → (Fin r → ℂ) → E → ℂ) (ω : Ω)
    (ν : Fin r → ℂ) (f : E → ℂ) : E → ℂ :=
  kpChamberGlue (kpEisensteinRealExponent D c ω)
    (fun ν => kpEisensteinSeries D σ (flatBorelFamily p f ν)) (EisC ω f) ν

/-- The continued normalized intertwining operator `M(w, ν)` glued from a family `MC w ω f` of
continuations: the normalized intertwining integral `kpNormalizedIntertwining` of the flat family
through `f` for `ν` in the chamber of the real exponent of `ω`, and `MC w ω f ν` elsewhere. -/
def kpContinuedIntertwining (MC : W → Ω → (E → ℂ) → (Fin r → ℂ) → E → ℂ) (w : W) (ω : Ω)
    (ν : Fin r → ℂ) (f : E → ℂ) : E → ℂ :=
  kpChamberGlue (kpEisensteinRealExponent D c ω)
    (fun ν => kpNormalizedIntertwining D hOpen hπ hA σ hσ μ w (flatBorelFamily p f ν) ν)
    (MC w ω f) ν

set_option backward.isDefEq.respectTransparency false in
/-- **Continuation from Bernstein–Lapid, Theorem 2.3 (1), (3), (4), (5).** For a finite
coefficient group and a Haar measure `μ` on `𝔸_K` of covolume one, suppose that for every
quasicharacter `ω` with `IsKPEisensteinCharacter` and real exponent `λ`:

* `hE`: there are continuations `Eis f` of the Eisenstein series of the flat families through the
  sections `f ∈ 𝓕₀(ω)` (`IsKPEisensteinContinuation`), meromorphic with one domain `U` at every
  `g`;
* `hM`: for every permutation `w` and conjugate character `ω₁`, there are continuations `Mw f` of
  the intertwining integrals (`IsKPIntertwiningContinuation`), meromorphic with one domain `U` at
  every `g`, with `Mw f ν ∈ 𝓕₀(ω₁)` for `ν ∈ U`;
* `hFE`: for all continuations `EP` of `E(f, ·)` with domain `DP`, `M'` of `M(w, ·) f` with
  domain `DM` and values in `𝓕₀(ω₁)`, and `EQ h` of `E(h, ·)` for `h ∈ 𝓕₀(ω₁)` with one domain
  `DQ`: `EP ν = EQ (M' ν) (wν)` for `ν ∈ DP ∩ DM` with `wν ∈ DQ`;
* `hCoc`: for all continuations `M₁` of `M(w, ·) f` with domain `D₁` and values in `𝓕₀(ω₁)`,
  `M₂` of `M(w' w, ·) f` with domain `D₂`, and `MQ h` of `M(w', ·) h` for `h ∈ 𝓕₀(ω₁)` with one
  domain `DQ`: `M₂ ν = MQ (M₁ ν) (wν)` for `ν ∈ D₁ ∩ D₂` with `wν ∈ DQ`.

Then `KPEisensteinContinuationProperties` holds. -/
theorem kpEisensteinContinuationProperties_of_smoothSections [Finite A]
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
    KPEisensteinContinuationProperties D c hOpen hπ hA σ hσ ε μ := by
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
    exact (isMeromorphicOn_kpChamberGlue_kpEisensteinSeries D c hOpen hπ hA σ hσ hω hl hf (hF f)
      (hEspec ω l hω hl f hf).1 (hEspec ω l hω hl f hf).2).1 ν hν
  have hMwEq : ∀ (ω : Ω) (l : Fin r → ℝ), IsKPEisensteinCharacter D c σ ε ω →
      IsKPEisensteinExponent D c ω l → ∀ (w : W), ∀ f ∈ S ω, ∀ ν ∈ UM ω l w (χ w ω),
      Mw w ω ν f = MC ω l w (χ w ω) f ν := by
    intro ω l hω hl w f hf ν hν
    have hl' := hlOf ω l hl
    simp only [Mw, kpContinuedIntertwining, hl']
    have hs := hMspec ω l hω hl w (χ w ω) (hconj w ω) f hf
    exact (isMeromorphicOn_kpChamberGlue_kpNormalizedIntertwining D c hOpen hπ hA σ hσ μ hμ hω hl
      hf (hF f) w hs.2.2 hs.1).1 ν hν
  refine ⟨Eis, Mw, U, fun ω l hω hl => ?_⟩
  have hl' := hlOf ω l hl
  -- `U ω` is open and dense
  have hUE : IsOpen (UE ω l) ∧ Dense (UE ω l) := by
    have h := (hEspec ω l hω hl 0 (S ω).zero_mem).2 1
    exact ⟨h.1, h.2.1⟩
  have hUM : ∀ w : W, IsOpen (UM ω l w (χ w ω)) ∧ Dense (UM ω l w (χ w ω)) := by
    intro w
    have h := (hMspec ω l hω hl w (χ w ω) (hconj w ω) 0 (S ω).zero_mem).1 1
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
    have hEg := (isMeromorphicOn_kpChamberGlue_kpEisensteinSeries D c hOpen hπ hA σ hσ hω hl hf
      (hF f) (hEspec ω l hω hl f hf).1 (hEspec ω l hω hl f hf).2).2 g
    refine ⟨?_, fun w => ?_⟩
    · have h := hEg.restrict_domain hUo hUd (hUsubE.trans subset_union_left)
      simpa only [Eis, kpContinuedEisensteinSeries, hl'] using h
    · have hs := hMspec ω l hω hl w (χ w ω) (hconj w ω) f hf
      have hMg := (isMeromorphicOn_kpChamberGlue_kpNormalizedIntertwining D c hOpen hπ hA σ hσ μ
        hμ hω hl hf (hF f) w hs.2.2 hs.1).2 g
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

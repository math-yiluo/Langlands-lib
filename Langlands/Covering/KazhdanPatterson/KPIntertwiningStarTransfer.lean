import Langlands.Covering.KazhdanPatterson.KPAdelicStoneVonNeumannProof
import Langlands.Covering.KazhdanPatterson.KPFactorizableTorusWeyl
import Langlands.Covering.KazhdanPatterson.KPFlatWhittakerUnfolding
import Langlands.Covering.KazhdanPatterson.KPNormalizedIntertwiningTransfer
import Langlands.Covering.KazhdanPatterson.KPSectionAverageNormalizedIntertwining
import Langlands.Covering.KazhdanPatterson.KPStarCharacterExistence
import Langlands.Covering.KazhdanPatterson.KPStarWeylCharacter

/-! # Finite transfer of standard intertwining integrals from star sections -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter _root_.MeasureTheory Langlands.Global Langlands.GeneralLinear NumberField
open Langlands.Covering.GenuineAutomorphic
open NormalizedTwoCocycle.Extension (projection)
open GroupScheme.GeneralLinear (diagonalMatrixUnits permGL)
open scoped Classical

attribute [local instance] trivialCoefficientAction

universe u v

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type v} [CommGroup A] [Finite A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ q, TopologicalSpace (D.localCocycle q).Extension]
  [∀ q, IsTopologicalGroup (D.localCocycle q).Extension]
  (hOpen : ∀ᶠ q in cofinite, IsOpen (D.liftedLevel q : Set (D.localCocycle q).Extension))
  (hπ : ∀ q, IsLocalHomeomorph (projection (D.localCocycle q)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (ε : A →* ℂˣ)

local notation "E" => D.cocycle.Extension
local notation "π" => kpNumberFieldAdelicProjection D
local notation "S₀" => kpRationalPowerCenterSubgroup D c σ
local notation "P" => kpPowerCenterPreimage D c
local notation "T" => kpAdelicTorusPreimage D
local notation "Γ" => kpEisensteinSections D c σ hOpen hπ hA hσ
local notation "U" => kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
local notation "diag" => σ.comp (diagonalMatrixUnits K)

/-- In the dominant chamber, the standard intertwining integral of a flat section
is a finite sum of the standard integrals of one flat star average evaluated at
rational torus translates. -/
def KPIntertwiningStarTransferStatement : Prop :=
  have := ‹Finite A›;
  letI := D.adelicTopology
  KPAdelicStoneVonNeumannProperties D c hOpen σ hσ ε →
  KPFactorizableSectionsProperties D c hOpen hπ hA σ hσ ε →
  Function.Injective ε →
  T ⊓ Subgroup.centralizer (S₀ : Set E) = S₀ →
  (∀ a ∈ P, ∀ b ∈ T, a * b = b * a) →
  (∀ (q : Langlands.Global.FinitePlace K), Sum.inl q ∈ kpNumberFieldTamePlaces (K := K) n →
    ∀ {x : (D.localCocycle (.inl q)).Extension}, x ∈ kpLocalTorusPreimage D (.inl q) →
      (∀ y ∈ D.liftedLevel (.inl q) ⊓ kpLocalTorusPreimage D (.inl q), Commute x y) →
        ∃ z ∈ kpLocalPowerCenterPreimage D c (.inl q),
          ∃ k ∈ D.liftedLevel (.inl q) ⊓ kpLocalTorusPreimage D (.inl q), x = z * k) →
  ∀ (ω : P →* ℂˣ) (l : Fin r → ℝ),
    IsKPEisensteinCharacter D c σ ε ω → IsKPEisensteinExponent D c ω l →
  ∀ (w : Equiv.Perm (Fin r)) (f : E → ℂ), f ∈ Γ ω → f ≠ 0 →
    ∃ (H : ∀ q, Subgroup (D.localCocycle q).Extension), IsKPLocalMaximalAbelianFamily D H ∧
      let Hs := kpAdelicLocalProduct D H
      ∃ (hc : P ≤ Hs) (hT : Hs ≤ T) (χ : Hs →* ℂˣ),
        IsKPStarCharacter D c σ Hs hc ω χ ∧
        letI : MeasurableSpace (kpStarQuotient D c σ H) := borel _
        ∃ μ : Measure (kpStarQuotient D c σ H), IsProbabilityMeasure μ ∧
          SMulInvariantMeasure Hs (kpStarQuotient D c σ H) μ ∧
        ∀ (μA : @Measure (Adeles K) (borel (Adeles K))), IsCovolumeOneAdeleHaar μA →
        ∀ g : E, ∃ F : Finset (Fin r → Kˣ), ∀ ν ∈ kpEisensteinConvergenceSet l,
          let fStar := kpSectionAverage π Hs S₀
            (hT.trans (kpAdelicTorusPreimage_le_borelPreimage D)) χ μ f
          borelIntertwiningIntegral U μA w (flatBorelFamily π f ν) g =
            ∑ t ∈ F, borelIntertwiningIntegral U μA w (flatBorelFamily π fStar ν) (diag t * g)

set_option maxHeartbeats 2400000 in
theorem kpIntertwiningStarTransfer : KPIntertwiningStarTransferStatement D c hOpen hπ hA σ hσ ε := by
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  intro hSvN hFact hε hSmax hPcent hdecomp ω l hω hl w f hf hf0
  let a := σ (permGL K w)
  let ω' := kpEisensteinWeylCharacter D c σ hσ w ω
  have hw : IsConjugateCharacter a ω ω' :=
    (isConjugateCharacter_iff_kpEisensteinWeylCharacter D c σ hσ w ω ω').mpr rfl
  have hω' : IsKPEisensteinCharacter D c σ ε ω' := hω.weyl D c σ hσ hOpen w
  obtain ⟨H, hH, _⟩ := exists_isKPLocalMaximalAbelianFamily D
  let Hs := kpAdelicLocalProduct D H
  have hc : P ≤ Hs := kpPowerCenterPreimage_le_kpAdelicLocalProduct D c hH hPcent
  have hT : Hs ≤ T := kpAdelicLocalProduct_le_kpAdelicTorusPreimage D H hH.1
  obtain ⟨ω₀, hω₀⟩ := (hSvN ω hω).1
  have hexg : ∃ g₀ : E, f g₀ ≠ 0 := by
    by_contra! h
    exact hf0 (funext h)
  obtain ⟨g₀, hg₀⟩ := hexg
  obtain ⟨χ, hχ⟩ := exists_isKPStarCharacter D c hOpen hπ hA σ hσ hPcent hω₀ hH hc hf hg₀
  obtain ⟨H', hH', heq⟩ := kpFactorizableTorusWeyl D σ hσ w H hH
  let Hs' := kpAdelicLocalProduct D H'
  have hT' : Hs' ≤ T := kpAdelicLocalProduct_le_kpAdelicTorusPreimage D H' hH'.1
  have hstar' : ∃ (hc' : P ≤ Hs') (χ' : Hs' →* ℂˣ),
      IsKPStarCharacter D c σ Hs' hc' ω' χ' ∧
      ∀ (h : Hs) (h' : Hs'), (h' : E) = a * h * a⁻¹ → χ' h' = χ h := by
    suffices h : ∀ J : Subgroup E, J = Hs.map (MulAut.conj a).toMonoidHom →
        ∃ (hc' : P ≤ J) (χ' : J →* ℂˣ), IsKPStarCharacter D c σ J hc' ω' χ' ∧
          ∀ (h : Hs) (h' : J), (h' : E) = a * h * a⁻¹ → χ' h' = χ h by
      exact h Hs' heq
    intro J hJ
    subst J
    obtain ⟨hc', χ', hχ', hχ'₀⟩ := exists_kpStarWeylCharacter D c σ hσ w Hs hOpen hc ω χ hχ
    refine ⟨hc', χ', hχ', fun h h' hh => ?_⟩
    exact (congrArg χ' (Subtype.ext hh)).trans (hχ'₀ h)
  obtain ⟨hc', χ', hχ', htransport⟩ := hstar'
  obtain ⟨⟨ω₀', hω₀'⟩, hSvN'⟩ := hSvN ω' hω'
  obtain ⟨hCompact', ⟨μ', hμ', hμ'inv⟩, _⟩ := hSvN' ω₀' hω₀' H' hH' hc' hT' χ' hχ'
  have d := kpAdelicStarDatum D c σ ε hOpen hπ hσ hε hSmax hPcent hdecomp
    ω' hω' ω₀' hω₀' H' hH' hc' χ' hχ'
  let : MeasurableSpace (kpStarQuotient D c σ H) := borel _
  let : BorelSpace (kpStarQuotient D c σ H) := ⟨rfl⟩
  have hpull : ∀ J : Subgroup E, J = Hs.map (MulAut.conj a).toMonoidHom →
      letI : MeasurableSpace (J ⧸ Subgroup.subgroupOf S₀ J) := borel _
      ∀ m : Measure (J ⧸ Subgroup.subgroupOf S₀ J), IsProbabilityMeasure m →
        SMulInvariantMeasure J (J ⧸ Subgroup.subgroupOf S₀ J) m →
        ∃ μ : Measure (kpStarQuotient D c σ H), IsProbabilityMeasure μ ∧
          SMulInvariantMeasure Hs (kpStarQuotient D c σ H) μ := by
    intro J hJ m hprob hinv
    subst J
    let J := Hs.map (MulAut.conj a).toMonoidHom
    let Q' := J ⧸ Subgroup.subgroupOf S₀ J
    let e : kpStarQuotient D c σ H ≃ₜ Q' := kpSectionWeylQuotient D c σ hσ w Hs
    let : MeasurableSpace Q' := borel _
    let : BorelSpace Q' := ⟨rfl⟩
    let m' : Measure Q' := m
    refine ⟨m'.map e.symm, ⟨?_⟩, ?_⟩
    · rw [Measure.map_apply e.symm.measurable MeasurableSet.univ]
      exact hprob.measure_univ
    · exact @smulInvariantMeasure_map_kpSectionConjugateQuotient_symm _ _ _ _ Hs S₀ a
        (conj_mem_kpRationalPowerCenterSubgroup_weyl_iff D c σ hσ w) m hinv
  obtain ⟨μ, hμ, hμinv⟩ := hpull Hs' heq μ' hμ' hμ'inv
  refine ⟨H, hH, hc, hT, χ, hχ, μ, hμ, hμinv, ?_⟩
  intro μA hμA g
  obtain ⟨F, hF⟩ := kpNormalizedIntertwiningTransfer D c hOpen hπ hA σ hσ
    μA hμA w ω ω' hw ω₀' hω₀' Hs' χ' d hCompact' μ' hμ' hμ'inv f hf g
  refine ⟨F.image Quotient.out, ?_⟩
  intro ν hν fStar
  rw [Finset.sum_image]
  · let height (x : E) := borelIwasawaHeightCharacter (ν ∘ w.symm) (π x)
    let M := kpNormalizedIntertwining D hOpen hπ hA σ hσ μA w (flatBorelFamily π f ν) ν
    let : MeasurableSpace (kpStarQuotient D c σ H') := borel _
    let Aout := kpSectionAverage π Hs' S₀
      (hT'.trans (kpAdelicTorusPreimage_le_borelPreimage D)) χ' μ' M
    have hmain : borelIntertwiningIntegral U μA w (flatBorelFamily π f ν) g = height g * M g := by
      obtain ⟨t, ht⟩ := exists_isBorelIwasawaDiagonal (π g)
      change _ = borelIwasawaHeightCharacter (ν ∘ w.symm) (π g) * M g
      rw [borelIntertwiningIntegral_eq_mul_kpNormalizedIntertwining D hOpen hπ hA σ hσ
        μA w _ ν ht, borelIwasawaHeightCharacter_eq_borelHeightCharacter _ ht]
      rfl
    have hterm (t : Fin r → Kˣ) :
        borelIntertwiningIntegral U μA w (flatBorelFamily π fStar ν) (diag t * g) =
          height g * Aout (diag t * g) := by
      have h := kpSectionAverageNormalizedIntertwining D c hOpen hπ hA σ hσ ε hFact
        ω l hω hl H hH hc hT χ hχ μ hμ hμinv μA hμA w Hs' heq hT' χ' htransport
        μ' hμ' hμ'inv f hf ν hν (diag t * g)
      change _ = height (diag t * g) * Aout (diag t * g) at h
      have hheight : height (diag t * g) = height g := by
        change borelIwasawaHeightCharacter _ (π (σ (diagonalMatrixUnits K t) * g)) = _
        rw [map_mul, hσ]
        exact borelIwasawaHeightCharacter_rational_mul _ _ (diagonalMatrixUnits_mem_singletons_parabolic t)
      rw [hheight] at h
      exact h
    simp_rw [hterm]
    rw [hmain, ← Finset.mul_sum]
    exact congrArg (height g * ·) (hF ν).2.symm
  · intro x _ y _ hxy
    exact (Quotient.out_eq x).symm.trans ((congrArg QuotientGroup.mk hxy).trans (Quotient.out_eq y))

end Langlands.KazhdanPatterson

import Langlands.Covering.KazhdanPatterson.KPContinuedConstantTermStatement
import Langlands.Covering.KazhdanPatterson.KPExceptionalConstantTermReduction
import Langlands.Covering.KazhdanPatterson.KPEisensteinChamberGluing
import Langlands.Covering.KazhdanPatterson.KPEisensteinFlatBorelExpansion
import Langlands.Covering.KazhdanPatterson.KPEisensteinWeylParameters
import Langlands.Covering.AdeleCovolumeHaar
import Langlands.Analysis.Meromorphic.IdentityTheorem

/-!
# The continued Borel constant term of the Kazhdan–Patterson Eisenstein series: reduction

`KPContinuedConstantTermStatement` asserts that the constant term along the Borel subgroup of the
continued Eisenstein series of Kazhdan and Patterson is meromorphic with the domain of holomorphy
of the series and equals the sum over the Weyl group of the continued intertwining integrals
(Proposition II.1.2 of *Metaplectic forms*, continued). This module derives it from two
statements:

* `KPContinuedConstantTermMeromorphyStatement`, the meromorphy of the constant term on the domain
  of the series, which is the third clause of the target word for word;
* `KPCoverSmoothSectionsStatement` (Bernstein–Lapid, Theorem 2.3 (1), (3), (4), (6), for all
  sections), of which only the meromorphic continuation of the intertwining integrals,
  `KPCoverSmoothIntertwiningMeromorphicContinuation`, is used.

`kpContinuedConstantTermProperties_of_intertwiningContinuation` is the implication for a cover
given by restricted-product cocycle data, with the continuation of the intertwining integrals as a
hypothesis; `kpContinuedConstantTermStatement_of_smoothSections` proves
`KPContinuedConstantTermReductionStatement`, the implication for the cover of Kazhdan and
Patterson. Neither input statement is proved here.

The continued intertwining coefficients are the normalized intertwining integrals on the chamber
of absolute convergence glued with the given continuations elsewhere (`kpChamberGlue`). The Borel
expansion of the continued series follows from the expansion in the range of absolute convergence
(`kpBorelConstantTerm_kpEisensteinSeries_flatBorelFamily`) by the identity theorem for
meromorphic functions (`IsMeromorphicOn.eq_of_eqOn_isOpen`).
-/

noncomputable section

set_option autoImplicit false

open private isMeromorphicOn_univ_of_differentiable from Langlands.Global.AdelicEisensteinCuspidalTestRootHyperplaneReduction

namespace Langlands.KazhdanPatterson

open Set Filter _root_.MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear NumberField Langlands.Analysis.Meromorphic
open KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)
open scoped Manifold

attribute [local instance] trivialCoefficientAction

universe u w

section Properties

variable {K : Type u} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {n : ℕ}
  [NeZero n] {r : ℕ} {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (ε : A →* ℂˣ) (μ : @Measure (Adeles K) (borel (Adeles K)))

/-- **The continued Borel constant term from the continued intertwining integrals.** For a finite
coefficient group and a Haar measure `μ` on `𝔸_K` of covolume one, suppose that

* `hMer`: the constant term of every continuation of the Eisenstein series is meromorphic on the
  domain of the continuation (`KPContinuedConstantTermMeromorphyProperties`);
* `hM`: for every admissible `ω` with real exponent `λ`, every section `f ∈ 𝓕₀(ω)` and every
  permutation `w`, the intertwining integral `M(w, ν) f` has a continuation `M'`
  (`IsKPIntertwiningContinuation`, an identity for `Re ν` sufficiently regular) with
  `ν ↦ M' ν g` meromorphic with one domain `UM` for every `g`.

Then `KPContinuedConstantTermProperties` holds, with the measure `μ`, the coefficients
`Mw w = kpChamberGlue λ (ν ↦ M(w, ν) f) M'` (the normalized intertwining integral of the flat family
through `f` on the chamber of absolute convergence, `M'` elsewhere) and
`DM = ⋂_w (UM w ∪ kpEisensteinConvergenceSet λ)`. -/
theorem kpContinuedConstantTermProperties_of_intertwiningContinuation [Finite A]
    (hμ : IsCovolumeOneAdeleHaar μ)
    (hMer : KPContinuedConstantTermMeromorphyProperties D c hOpen hπ hA σ hσ ε)
    (hM : letI := D.adelicTopology
      ∀ (ω : kpPowerCenterPreimage D c →* ℂˣ) (l : Fin r → ℝ),
      IsKPEisensteinCharacter D c σ ε ω → IsKPEisensteinExponent D c ω l →
      ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω, ∀ w : Equiv.Perm (Fin r),
      ∃ (M' : (Fin r → ℂ) → D.cocycle.Extension → ℂ) (UM : Set (Fin r → ℂ)),
        (∀ g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => M' ν g) UM) ∧
        IsKPIntertwiningContinuation (kpNumberFieldAdelicProjection D)
          (borelIntertwiningIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ w)
          w f M') :
    KPContinuedConstantTermProperties D c hOpen hπ hA σ hσ ε := by
  classical
  intro ω l hω hl Eis U hEis hU f hf
  let := D.adelicTopology
  set p := kpNumberFieldAdelicProjection D with hp
  set F : (Fin r → ℂ) → D.cocycle.Extension → ℂ := flatBorelFamily p f with hFdef
  have hF : IsFlatBorelFamily p f F := isFlatBorelFamily_flatBorelFamily p f
  choose M' UM hM'mer hM'cont using hM ω l hω hl f hf
  -- the continued intertwining coefficients and their common domain
  let Mw : Equiv.Perm (Fin r) → (Fin r → ℂ) → D.cocycle.Extension → ℂ := fun w =>
    kpChamberGlue l (fun ν => kpNormalizedIntertwining D hOpen hπ hA σ hσ μ w (F ν) ν) (M' w)
  have hglue := fun w => isMeromorphicOn_kpChamberGlue_kpNormalizedIntertwining D c hOpen hπ hA σ
    hσ μ hμ hω hl hf hF w (hM'cont w) (hM'mer w)
  let DM : Set (Fin r → ℂ) := ⋂ w, (UM w ∪ kpEisensteinConvergenceSet l)
  have hUMo : ∀ w, IsOpen (UM w ∪ kpEisensteinConvergenceSet l) := fun w =>
    ((hglue w).2 1).1
  have hUMd : ∀ w, Dense (UM w ∪ kpEisensteinConvergenceSet l) := fun w =>
    ((hglue w).2 1).2.1
  have hDMo : IsOpen DM := isOpen_iInter_of_finite hUMo
  have hDMd : Dense DM := dense_iInter_of_isOpen hUMo hUMd
  have hMwmer : ∀ w g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Mw w ν g) DM :=
    fun w g => ((hglue w).2 g).restrict_domain hDMo hDMd (iInter_subset _ w)
  have hMwC : ∀ w, ∀ ν ∈ kpEisensteinConvergenceSet l,
      Mw w ν = kpNormalizedIntertwining D hOpen hπ hA σ hσ μ w (F ν) ν :=
    fun w ν hν => kpChamberGlue_of_mem l _ _ hν
  -- the constant term of the continued series is meromorphic on `U`
  have hCT := hMer ω l hω hl Eis U hEis hU f hf
  refine ⟨μ, hμ, Mw, DM, hMwmer, ?_, hCT, ?_⟩
  · -- the coefficients are the normalized intertwining integrals on the chamber
    intro ν hν G hG w g t ht
    obtain rfl : G = F := hG.eq_flatBorelFamily
    rw [hMwC w ν hν]
    exact borelIntertwiningIntegral_eq_mul_kpNormalizedIntertwining D hOpen hπ hA σ hσ μ w _ ν ht
  · -- the Borel expansion, by the identity theorem from the chamber
    intro ν hν g
    set t₀ := (exists_isBorelIwasawaDiagonal (p g)).choose with ht₀def
    have ht₀ : IsBorelIwasawaDiagonal (p g) t₀ :=
      (exists_isBorelIwasawaDiagonal (p g)).choose_spec
    have hR : IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ)
        (fun ν => ∑ w : Equiv.Perm (Fin r), flatBorelFamily p (Mw w ν) (fun i => ν (w⁻¹ i)) g)
        DM := by
      refine isMeromorphicOn_sum Finset.univ hDMo hDMd fun w _ => ?_
      have hh : IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ)
          (fun ν : Fin r → ℂ => borelHeightCharacter (fun i => ν (w⁻¹ i)) t₀) univ :=
        isMeromorphicOn_univ_of_differentiable ((differentiable_borelHeightCharacter t₀).comp
          (differentiable_pi.2 fun i => differentiable_apply (w⁻¹ i)))
      have hprod := hh.mul (hMwmer w g)
      rw [univ_inter] at hprod
      exact hprod
    obtain ⟨ν₀, hν₀, -⟩ := exists_mem_kpEisensteinConvergenceSet_isKPRegularParameter l 0
    refine IsMeromorphicOn.eq_of_eqOn_isOpen (hCT g) hR (isOpen_kpEisensteinConvergenceSet l)
      ⟨ν₀, hν₀⟩ (fun s hs _ _ => ?_) ν hν.1 hν.2
    show borelConstantTerm (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) (Eis s f) g =
      ∑ w : Equiv.Perm (Fin r), flatBorelFamily p (Mw w s) (fun i => s (w⁻¹ i)) g
    rw [hEis s hs f hf F hF]
    refine (kpBorelConstantTerm_kpEisensteinSeries_flatBorelFamily D c hOpen hπ hA σ hσ μ hμ hω hl
      hf hF hs g).2.trans (Finset.sum_congr rfl fun w _ => ?_)
    rw [borelIntertwiningIntegral_eq_mul_kpNormalizedIntertwining D hOpen hπ hA σ hσ μ w (F s) s
      ht₀, ← hMwC w s hs]
    rfl

end Properties

/-- The meromorphy of the constant term of the continued series
(`KPContinuedConstantTermMeromorphyStatement`) and Bernstein–Lapid, Theorem 2.3, for all sections
of the Kazhdan–Patterson cover (`KPCoverSmoothSectionsStatement`) imply the continued Borel
constant-term formula `KPContinuedConstantTermStatement`. -/
def KPContinuedConstantTermReductionStatement : Prop :=
  KPContinuedConstantTermMeromorphyStatement.{u} → KPCoverSmoothSectionsStatement.{u} →
    KPContinuedConstantTermStatement.{u}

/-- Proof of `KPContinuedConstantTermReductionStatement`: apply
`kpContinuedConstantTermProperties_of_intertwiningContinuation` with the covolume-one measure
`adeleCovolumeHaar K`, taking the continuations of the intertwining integrals from
`KPCoverSmoothIntertwiningMeromorphicContinuation` for the conjugate character
`kpEisensteinWeylCharacter w ω`. -/
theorem kpContinuedConstantTermStatement_of_smoothSections :
    KPContinuedConstantTermReductionStatement.{u} := by
  intro hMer hSmooth K _ _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ ε hε
  let D := WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
  let σ := WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor
  have hσ := WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs
    hcoeff hTor
  refine kpContinuedConstantTermProperties_of_intertwiningContinuation D c hOpen hπ _ σ hσ ε
    (adeleCovolumeHaar K) (isCovolumeOneAdeleHaar_adeleCovolumeHaar K)
    (hMer K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε) ?_
  intro ω l hω hl f hf w
  obtain ⟨M, UM, hMspec⟩ := (hSmooth K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε
    (adeleCovolumeHaar K) hε (isCovolumeOneAdeleHaar_adeleCovolumeHaar K)).2.1 ω l hω hl w
    (kpEisensteinWeylCharacter D c σ hσ w ω)
    ((isConjugateCharacter_iff_kpEisensteinWeylCharacter D c σ hσ w ω _).mpr rfl)
  exact ⟨M f, UM, (hMspec f hf).1, (hMspec f hf).2.2⟩

end Langlands.KazhdanPatterson

import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueNonvanishingStatement
import Langlands.Covering.KazhdanPatterson.KPExceptionalGlobalKernelStatement
import Langlands.Covering.KazhdanPatterson.KPLongIntertwiningContinuation
import Langlands.Covering.KazhdanPatterson.KPExceptionalLongIntertwinerNonvanishingStatement
import Langlands.Covering.AdeleCovolumeHaar
import Langlands.Global.AdeleQuotientCompactProof

/-!
# Nonvanishing of the exceptional residue from the constant term

The constant term of the residue `θ f` along the Borel subgroup is the normalized long
intertwining operator `Ĩ f` (Kazhdan–Patterson, §II.1, p. 114), so `θ f = 0` exactly when
`Ĩ f = 0` (`KPExceptionalGlobalKernelStatement`). This module proves that
`KPExceptionalResidueNonvanishingStatement` follows from that comparison, the meromorphic
continuation of the long intertwining integral (`KPEisensteinContinuationStatement`) and the
nonvanishing of `Ĩ` on `𝓕₀(ω)` (`KPExceptionalLongIntertwinerNonvanishingStatement`).
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter _root_.MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear NumberField Langlands.Analysis.Meromorphic
open KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)
open scoped Manifold

attribute [local instance] trivialCoefficientAction

universe u w

/-- A function meromorphic with domain of holomorphy `U` is meromorphic with domain of
holomorphy `U ∩ V` for every open dense `V`. -/
private theorem isMeromorphicOn_inter_of_isOpen_dense {m : ℕ} {f : (Fin m → ℂ) → ℂ}
    {U V : Set (Fin m → ℂ)} (hf : IsMeromorphicOn 𝓘(ℂ, Fin m → ℂ) f U) (hVo : IsOpen V)
    (hVd : Dense V) : IsMeromorphicOn 𝓘(ℂ, Fin m → ℂ) f (U ∩ V) := by
  obtain ⟨hUo, hUd, hhol, hloc⟩ := hf
  refine ⟨hUo.inter hVo, hUd.inter_of_isOpen_left hVd hUo,
    fun κ => (hhol κ).mono Set.inter_subset_left, fun s₀ => ?_⟩
  obtain ⟨W, hWo, hWc, hsW, g, h, hg, hg0, hh, hgh⟩ := hloc s₀
  exact ⟨W, hWo, hWc, hsW, g, h, hg, hg0, hh, fun s hs => hgh s ⟨hs.1.1, hs.2⟩⟩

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

/-- The kernel comparison and the continuation and nonvanishing of the longest intertwining
integral give a section `f ∈ 𝓕₀(ω)` with `θ f ≠ 0`. -/
theorem exists_ne_zero_of_isKPExceptionalResidue_of_longContinuation
    (hGK : KPExceptionalGlobalKernelProperties D c hOpen hπ hA σ hσ ε μ)
    (hCont : KPLongIntertwiningContinuationProperties D c hOpen hπ hA σ hσ ε μ)
    (hNV : KPExceptionalLongIntertwinerNonvanishingProperties D c hOpen hπ hA σ hσ ε μ)
    (ω : kpPowerCenterPreimage D c →* ℂˣ) (l : Fin r → ℝ)
    (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
    (hexc : IsKPAdelicExceptionalCharacter D c ω) (χ : Fin r → Fin r → HeckeCharacter K)
    (hχ : ∀ i j : Fin r, i < j → IsKPRootPowerHeckeCharacter D c ω i j (χ i j))
    (Λ : Fin r → Fin r → ℂ → ℂ)
    (hΛ : ∀ i j : Fin r, i < j → (χ i j).IsCompletedLFunction (Λ i j))
    (Eis : (Fin r → ℂ) → (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ)
    (U : Set (Fin r → ℂ))
    (hEis : ∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
      ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω,
      ∀ F : (Fin r → ℂ) → D.cocycle.Extension → ℂ,
        IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F →
        Eis ν f = kpEisensteinSeries D σ (F ν))
    (hmero : ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω, ∀ g : D.cocycle.Extension,
      IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Eis ν f g) U)
    (θ : (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ)
    (hθ : IsKPExceptionalResidue D (kpEisensteinSections D c σ hOpen hπ hA hσ ω) Λ Eis U θ) :
    ∃ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω, θ f ≠ 0 := by
  obtain ⟨Iw, UC, hch, hCmero⟩ := hCont ω l hω hl
  obtain ⟨hUCo, hUCd, -⟩ :=
    hCmero 0 (kpEisensteinSections D c σ hOpen hπ hA hσ ω).zero_mem 1
  have hθ' : IsKPExceptionalResidue D (kpEisensteinSections D c σ hOpen hπ hA hσ ω) Λ Eis
      (U ∩ UC) θ := fun f hf g =>
    (hθ f hf g).mono_left (nhdsWithin_mono _ fun ν hν => ⟨hν.1.1, hν.2⟩)
  have hmeroE : ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω, ∀ g : D.cocycle.Extension,
      IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Eis ν f g) (U ∩ UC) := fun f hf g =>
    isMeromorphicOn_inter_of_isOpen_dense (hmero f hf g) hUCo hUCd
  have hmeroI : ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω, ∀ g : D.cocycle.Extension,
      IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Iw ν f g) (U ∩ UC) := by
    intro f hf g
    obtain ⟨hUo, hUd, -⟩ := hmero f hf g
    rw [Set.inter_comm]
    exact isMeromorphicOn_inter_of_isOpen_dense (hCmero f hf g) hUo hUd
  obtain ⟨⟨Ĩ, hĨ⟩, hcomp⟩ :=
    hGK ω l hω hl hexc χ hχ Λ hΛ Eis Iw (U ∩ UC)
      (fun ν hν f hf F hF => ⟨hEis ν hν f hf F hF, hch ν hν f hf F hF⟩)
      (fun f hf g => ⟨hmeroE f hf g, hmeroI f hf g⟩)
  obtain ⟨f, hf, hne⟩ :=
    hNV ω l hω hl hexc χ hχ Λ hΛ Iw (U ∩ UC) hch hmeroI Ĩ hĨ
  exact ⟨f, hf, fun hθf => hne ((hcomp θ Ĩ hθ' hĨ f hf).2.2.1 hθf)⟩

/-- The nonvanishing reduction using the general Eisenstein continuation properties. -/
theorem exists_ne_zero_of_isKPExceptionalResidue
    (hGK : KPExceptionalGlobalKernelProperties D c hOpen hπ hA σ hσ ε μ)
    (hCont : KPEisensteinContinuationProperties D c hOpen hπ hA σ hσ ε μ)
    (hNV : KPExceptionalLongIntertwinerNonvanishingProperties D c hOpen hπ hA σ hσ ε μ)
    (ω : kpPowerCenterPreimage D c →* ℂˣ) (l : Fin r → ℝ)
    (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
    (hexc : IsKPAdelicExceptionalCharacter D c ω) (χ : Fin r → Fin r → HeckeCharacter K)
    (hχ : ∀ i j : Fin r, i < j → IsKPRootPowerHeckeCharacter D c ω i j (χ i j))
    (Λ : Fin r → Fin r → ℂ → ℂ)
    (hΛ : ∀ i j : Fin r, i < j → (χ i j).IsCompletedLFunction (Λ i j))
    (Eis : (Fin r → ℂ) → (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ)
    (U : Set (Fin r → ℂ))
    (hEis : ∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
      ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω,
      ∀ F : (Fin r → ℂ) → D.cocycle.Extension → ℂ,
        IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F →
          Eis ν f = kpEisensteinSeries D σ (F ν))
    (hmero : ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω, ∀ g : D.cocycle.Extension,
      IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Eis ν f g) U)
    (θ : (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ)
    (hθ : IsKPExceptionalResidue D (kpEisensteinSections D c σ hOpen hπ hA hσ ω) Λ Eis U θ) :
    ∃ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω, θ f ≠ 0 :=
  exists_ne_zero_of_isKPExceptionalResidue_of_longContinuation D c hOpen hπ hA σ hσ ε μ hGK
    (kpLongIntertwiningContinuationProperties_of_continuation D c hOpen hπ hA σ hσ ε μ hCont)
    hNV ω l hω hl hexc χ hχ Λ hΛ Eis U hEis hmero θ hθ

end Properties

/-- `KPExceptionalResidueNonvanishingStatement` follows from the comparison of the residue with the
normalized long intertwining operator (`KPExceptionalGlobalKernelStatement`), the meromorphic
continuation of the intertwining integrals (`KPEisensteinContinuationStatement`) and the
nonvanishing of the normalized long intertwining operator
(`KPExceptionalLongIntertwinerNonvanishingStatement`). -/
def KPExceptionalResidueNonvanishingReduction : Prop :=
  KPExceptionalGlobalKernelStatement.{u} → KPEisensteinContinuationStatement.{u} →
    KPExceptionalLongIntertwinerNonvanishingStatement.{u} →
    KPExceptionalResidueNonvanishingStatement.{u}

theorem kpExceptionalResidueNonvanishingReduction :
    KPExceptionalResidueNonvanishingReduction.{u} := by
  intro hGK hCont hNV K _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ ε hε
  have : CompactSpace (AdeleQuotient K) := compactSpace_adeleQuotient K
  have hμ := isCovolumeOneAdeleHaar_adeleCovolumeHaar K
  exact exists_ne_zero_of_isKPExceptionalResidue _ c hOpen hπ _ _ _ ε (adeleCovolumeHaar K)
    (hGK K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε (adeleCovolumeHaar K) hε hμ)
    (hCont K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε (adeleCovolumeHaar K) hε hμ)
    (hNV K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε (adeleCovolumeHaar K) hε hμ)

end Langlands.KazhdanPatterson

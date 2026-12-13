import Langlands.Covering.KazhdanPatterson.KPExceptionalGlobalKernelKFiniteStatement
import Langlands.Covering.KazhdanPatterson.KPEisensteinContinuationKFiniteStatement
import Langlands.Covering.KazhdanPatterson.KPExceptionalLongIntertwinerNonvanishingKFiniteStatement
import Langlands.Covering.AdeleCovolumeHaar
import Langlands.Global.AdeleQuotientCompactProof
import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueNonvanishingKFiniteStatement
import Langlands.Analysis.Meromorphic.ScalarIdentity

/-! # Nonvanishing of the exceptional residue on compact-finite sections -/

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
integral give a compact-finite section `f ∈ 𝓕₀(ω)` with `θ f ≠ 0`. -/
theorem exists_ne_zero_of_isKPExceptionalResidue_kFinite
    (hGK : KPExceptionalGlobalKernelKFiniteProperties D c hOpen hπ hA σ hσ ε μ)
    (hCont : KPEisensteinContinuationKFiniteProperties D c hOpen hπ hA σ hσ ε μ)
    (hNV : KPExceptionalLongIntertwinerNonvanishingKFiniteProperties D c hOpen hπ hA σ hσ ε μ)
    (ω : kpPowerCenterPreimage D c →* ℂˣ) (l : Fin r → ℝ)
    (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
    (hexc : IsKPAdelicExceptionalCharacter D c ω) (χ : Fin r → Fin r → HeckeCharacter K)
    (hχ : ∀ i j : Fin r, i < j → IsKPRootPowerHeckeCharacter D c ω i j (χ i j))
    (Λ : Fin r → Fin r → ℂ → ℂ)
    (hΛ : ∀ i j : Fin r, i < j → (χ i j).IsCompletedLFunction (Λ i j))
    (Eis : (Fin r → ℂ) → (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ)
    (U : Set (Fin r → ℂ))
    (hEis : ∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
      ∀ f ∈ kpArchimedeanFiniteEisensteinSections D σ c hOpen hπ hA hσ ω,
      ∀ F : (Fin r → ℂ) → D.cocycle.Extension → ℂ,
        IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F →
        Eis ν f = kpEisensteinSeries D σ (F ν))
    (hmero : ∀ f ∈ kpArchimedeanFiniteEisensteinSections D σ c hOpen hπ hA hσ ω, ∀ g : D.cocycle.Extension,
      IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Eis ν f g) U)
    (θ : (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ)
    (hθ : IsKPExceptionalResidue D (kpArchimedeanFiniteEisensteinSections D σ c hOpen hπ hA hσ ω) Λ Eis U θ) :
    ∃ f ∈ kpArchimedeanFiniteEisensteinSections D σ c hOpen hπ hA hσ ω, θ f ≠ 0 := by
  let S := kpArchimedeanFiniteEisensteinSections D σ c hOpen hπ hA hσ ω
  have hS (f : D.cocycle.Extension → ℂ) :=
    mem_kpArchimedeanFiniteEisensteinSections D σ c hOpen hπ hA hσ (ω := ω) (f := f)
  obtain ⟨_, Mw, V, h⟩ := hCont
  obtain ⟨hch, hmer, -⟩ := h ω l hω hl
  let Iw := Mw Fin.revPerm ω
  have hIw : ∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
      ∀ f ∈ S, ∀ F : (Fin r → ℂ) → D.cocycle.Extension → ℂ,
      IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F →
      ∀ (g : D.cocycle.Extension) (t : Fin r → Ideles K),
      IsBorelIwasawaDiagonal (kpNumberFieldAdelicProjection D g) t →
      letI := D.adelicTopology
      borelIntertwiningIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ
        Fin.revPerm (F ν) g = borelHeightCharacter (fun i => ν (Fin.rev i)) t * Iw ν f g := by
    intro ν hν f hf F hF g t ht
    simpa only [Equiv.Perm.inv_def, Fin.revPerm_symm, Fin.revPerm_apply, Iw] using
      (hch ν hν f ((hS f).mp hf) F hF).2 Fin.revPerm g t ht
  obtain ⟨hUo, hUd, -⟩ := hmero 0 S.zero_mem 1
  obtain ⟨hVo, hVd, -⟩ := (hmer 0 ((hS 0).mp S.zero_mem) 1).2 Fin.revPerm
  have hopen := hUo.inter hVo
  have hdense := hUd.inter_of_isOpen_left hVd hUo
  have hImer : ∀ f ∈ S, ∀ g : D.cocycle.Extension,
      IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Iw ν f g) (U ∩ V ω) := fun f hf g =>
    ((hmer f ((hS f).mp hf) g).2 Fin.revPerm).restrict_domain hopen hdense Set.inter_subset_right
  obtain ⟨⟨Ĩ, hĨ⟩, hcomp⟩ := hGK ω l hω hl hexc χ hχ Λ hΛ Eis Iw (U ∩ V ω)
    (fun ν hν f hf F hF => ⟨hEis ν hν f ((hS f).mpr hf) F hF, hIw ν hν f ((hS f).mpr hf) F hF⟩)
    (fun f hf g => ⟨(hmero f ((hS f).mpr hf) g).restrict_domain hopen hdense Set.inter_subset_left,
      hImer f ((hS f).mpr hf) g⟩)
  obtain ⟨f, hf, hne⟩ := hNV ω l hω hl hexc χ hχ Λ hΛ Iw (U ∩ V ω) hIw hImer Ĩ
    (fun f hf => hĨ f ((hS f).mp hf))
  refine ⟨f, hf, fun hz => hne ((hcomp θ Ĩ ?_ hĨ f ((hS f).mp hf)).2.2.1 hz)⟩
  intro x hx g
  exact (hθ x ((hS x).mpr hx) g).mono_left (nhdsWithin_mono _ fun ν hν => ⟨hν.1.1, hν.2⟩)

end Properties

/-- The compact-finite global kernel comparison, continuation and nonvanishing of the
normalized long operator suffice for nonvanishing of the compact-finite residue. -/
def KPExceptionalResidueNonvanishingKFiniteReduction : Prop :=
  KPExceptionalGlobalKernelKFiniteStatement.{u} → KPEisensteinContinuationKFiniteStatement.{u} →
    KPExceptionalLongIntertwinerNonvanishingKFiniteStatement.{u} →
    KPExceptionalResidueNonvanishingKFiniteStatement.{u}

theorem kpExceptionalResidueNonvanishingKFiniteReduction :
    KPExceptionalResidueNonvanishingKFiniteReduction.{u} := by
  intro hGK hCont hNV K _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ ε hε
  have : CompactSpace (AdeleQuotient K) := compactSpace_adeleQuotient K
  have hμ := isCovolumeOneAdeleHaar_adeleCovolumeHaar K
  exact exists_ne_zero_of_isKPExceptionalResidue_kFinite _ c hOpen hπ _ _ _ ε (adeleCovolumeHaar K)
    (hGK K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε (adeleCovolumeHaar K) hε hμ)
    (hCont K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε (adeleCovolumeHaar K) hε hμ)
    (hNV K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε (adeleCovolumeHaar K) hε hμ)

end Langlands.KazhdanPatterson

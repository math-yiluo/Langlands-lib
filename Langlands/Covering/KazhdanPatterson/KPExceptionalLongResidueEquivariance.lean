import Langlands.Covering.KazhdanPatterson.KPEisensteinLimitEquivarianceStatement
import Langlands.Covering.KazhdanPatterson.KPEisensteinConstantTermPrincipleStatement
import Langlands.Covering.KazhdanPatterson.KPExceptionalConstantTermHolomorphyStatement
import Langlands.Covering.KazhdanPatterson.KPExceptionalNormalizingFactor
import Langlands.Covering.KazhdanPatterson.KPExceptionalGlobalKernelSmallRank
import Langlands.Analysis.SeveralComplex.DifferentiableAnalytic

/-!
# Equivariance of the normalized long intertwining limit at an exceptional point

If the Borel constant term of every residue `θ f` is `Ĩ f`, then the right covariance of `θ`
passes to `Ĩ`, and `θ f = 0` forces `Ĩ f = 0`. Combined with the statements on the continued
Eisenstein series of Kazhdan and Patterson (the principle of the constant term, the holomorphy of
the normalized constant term at an exceptional point, and the equivariance of normalized limits),
this gives the equivariance conjunct and one direction of the kernel conjunct of
`KPExceptionalGlobalKernelProperties` from its constant term conjunct.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.Covering.GenuineAutomorphic

open Langlands.Global Langlands.GeneralLinear

universe u v

variable {K : Type u} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {r : ℕ}
  {E : Type v} [Group E] [TopologicalSpace E] {p : E →* AdelicGL K r} {s : RationalGL K r →* E}

/-- Let `S` be stable under right translations, and let `θ` and `Ĩ` be maps on functions such
that `θ` commutes with right translations on `S` and the Borel constant term of `θ f` is `Ĩ f`
for `f ∈ S`. Then `Ĩ` commutes with right translations on `S`, and `θ f = 0` implies `Ĩ f = 0`. -/
theorem borelConstantTerm_comparison_of_rightTranslation (U : UnipotentLiftFamily p s)
    {S : Set (E → ℂ)} (hS : ∀ f ∈ S, ∀ h : E, Whittaker.rightTranslation ℂ E h f ∈ S)
    {θ Ĩ : (E → ℂ) → E → ℂ}
    (hθ : ∀ f ∈ S, ∀ h : E,
      θ (Whittaker.rightTranslation ℂ E h f) = Whittaker.rightTranslation ℂ E h (θ f))
    (hct : ∀ f ∈ S, borelConstantTerm U (θ f) = Ĩ f) {f : E → ℂ} (hf : f ∈ S) :
    (∀ h : E,
      Ĩ (Whittaker.rightTranslation ℂ E h f) = Whittaker.rightTranslation ℂ E h (Ĩ f)) ∧
      (θ f = 0 → Ĩ f = 0) := by
  refine ⟨fun h => ?_, fun h0 => ?_⟩
  · rw [← hct _ (hS f hf h), hθ f hf h, borelConstantTerm_rightTranslation, hct f hf]
  · rw [← hct f hf, h0, borelConstantTerm_zero]

end Langlands.Covering.GenuineAutomorphic

namespace Langlands.KazhdanPatterson

open Filter Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear NumberField Langlands.Analysis.Meromorphic
open KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)
open scoped Manifold _root_.Topology

attribute [local instance] trivialCoefficientAction

universe u w

section Properties

variable {K : Type u} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {n : ℕ}
  [NeZero n] {r : ℕ} {A : Type w} [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A} {c : ℤ}
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  {hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension)}
  {hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v))}
  {hA : ∀ a : A, a ^ n = 1} {σ : RationalGL K r →* D.cocycle.Extension}
  {hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ}
  {ε : A →* ℂˣ}

/-- At an exceptional point, if the normalized continued Eisenstein series is holomorphic at `0`
(for each section and each point of the cover) and normalized limits of the continued series are
equivariant (`KPEisensteinLimitEquivarianceProperties`), then for every residue `θ` and every map
`Ĩ` with `borelConstantTerm (θ f) = Ĩ f` on the sections, `Ĩ` commutes with right translations on
the sections, and `θ f = 0` implies `Ĩ f = 0`. -/
theorem IsKPExceptionalResidue.longResidue_rightTranslation_of_limitEquivariance
    (hE : KPEisensteinLimitEquivarianceProperties D c hOpen hπ hA σ hσ ε)
    {ω : kpPowerCenterPreimage D c →* ℂˣ} {l : Fin r → ℝ}
    (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
    (hexc : IsKPAdelicExceptionalCharacter D c ω)
    {Λ : Fin r → Fin r → ℂ → ℂ} (hΛ : ∀ i j : Fin r, i < j → MeromorphicOn (Λ i j) Set.univ)
    {Eis : (Fin r → ℂ) → (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ}
    {U : Set (Fin r → ℂ)}
    (hEis : ∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
      ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω,
      ∀ F : (Fin r → ℂ) → D.cocycle.Extension → ℂ,
        IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F →
        Eis ν f = kpEisensteinSeries D σ (F ν))
    (hmer : ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω, ∀ g : D.cocycle.Extension,
      IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Eis ν f g) U)
    {C : (Fin r → ℂ) → ℂ} (hCa : AnalyticAt ℂ C 0)
    (hC : ∀ᶠ ν in 𝓝 (0 : Fin r → ℂ),
      (∀ i j : Fin r, i < j → AnalyticAt ℂ (Λ i j) (n * (ν i - ν j))) →
      C ν = (∏ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2),
        Λ p.1 p.2 (n * (ν p.1 - ν p.2)))⁻¹)
    (hH : ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω, ∀ g : D.cocycle.Extension,
      ∃ H : (Fin r → ℂ) → ℂ, AnalyticAt ℂ H 0 ∧
        ∀ᶠ ν in 𝓝 (0 : Fin r → ℂ), ν ∈ U → C ν * Eis ν f g = H ν)
    {θ Ĩ : (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ}
    (hθ : IsKPExceptionalResidue D (kpEisensteinSections D c σ hOpen hπ hA hσ ω) Λ Eis U θ)
    (hct : ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω,
      (letI := D.adelicTopology
       borelConstantTerm (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) (θ f)) = Ĩ f)
    {f : D.cocycle.Extension → ℂ} (hf : f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω) :
    (∀ h : D.cocycle.Extension,
      Ĩ (Whittaker.rightTranslation ℂ D.cocycle.Extension h f) =
        Whittaker.rightTranslation ℂ D.cocycle.Extension h (Ĩ f)) ∧
      (θ f = 0 → Ĩ f = 0) := by
  let := D.adelicTopology
  exact borelConstantTerm_comparison_of_rightTranslation
    (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ)
    (S := (kpEisensteinSections D c σ hOpen hπ hA hσ ω : Set (D.cocycle.Extension → ℂ)))
    (fun f₁ hf₁ h => rightTranslation_mem_kpEisensteinSections D c hOpen hπ hA σ hσ hf₁ h)
    (fun f₁ hf₁ h => hθ.rightTranslation_eq_of_limitEquivariance hE hω hl hexc hΛ hEis hmer hCa
      hC hH hf₁ (rightTranslation_mem_kpEisensteinSections D c hOpen hπ hA σ hσ hf₁ h))
    hct hf

/-- At an exceptional point, the principle of the constant term
(`KPEisensteinConstantTermPrincipleStatement`), the holomorphy of the normalized constant term
(`KPExceptionalConstantTermHolomorphyProperties`) and the equivariance of normalized limits
(`KPEisensteinLimitEquivarianceProperties`) give: every residue `θ` of the continued Eisenstein
series commutes with right translations on the sections. -/
theorem IsKPExceptionalResidue.rightTranslation_eq_of_constantTermPrinciple [Finite A]
    (hP : KPEisensteinConstantTermPrincipleStatement.{u, w})
    (hT : KPExceptionalConstantTermHolomorphyProperties D c hOpen hπ hA σ hσ ε)
    (hE : KPEisensteinLimitEquivarianceProperties D c hOpen hπ hA σ hσ ε)
    {ω : kpPowerCenterPreimage D c →* ℂˣ} {l : Fin r → ℝ}
    (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
    (hexc : IsKPAdelicExceptionalCharacter D c ω)
    {χ : Fin r → Fin r → HeckeCharacter K}
    (hχ : ∀ i j : Fin r, i < j → IsKPRootPowerHeckeCharacter D c ω i j (χ i j))
    {Λ : Fin r → Fin r → ℂ → ℂ} (hΛ : ∀ i j : Fin r, i < j → (χ i j).IsCompletedLFunction (Λ i j))
    {Eis : (Fin r → ℂ) → (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ}
    {U : Set (Fin r → ℂ)}
    (hEis : ∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
      ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω,
      ∀ F : (Fin r → ℂ) → D.cocycle.Extension → ℂ,
        IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F →
        Eis ν f = kpEisensteinSeries D σ (F ν))
    (hmer : ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω, ∀ g : D.cocycle.Extension,
      IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Eis ν f g) U)
    {θ : (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ}
    (hθ : IsKPExceptionalResidue D (kpEisensteinSections D c σ hOpen hπ hA hσ ω) Λ Eis U θ)
    {f : D.cocycle.Extension → ℂ} (hf : f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω)
    (h : D.cocycle.Extension) :
    θ (Whittaker.rightTranslation ℂ D.cocycle.Extension h f) =
      Whittaker.rightTranslation ℂ D.cocycle.Extension h (θ f) := by
  obtain ⟨C, hCa, hC⟩ := hexc.exists_analyticAt_normalizingFactor hl hχ hΛ
  have hΛm : ∀ i j : Fin r, i < j → MeromorphicOn (Λ i j) Set.univ := fun i j hij => by
    have h := hΛ i j hij
    unfold HeckeCharacter.IsCompletedLFunction at h
    exact h.1
  have hH : ∀ f₁ ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω, ∀ g : D.cocycle.Extension,
      ∃ H : (Fin r → ℂ) → ℂ, AnalyticAt ℂ H 0 ∧
        ∀ᶠ ν in 𝓝 (0 : Fin r → ℂ), ν ∈ U → C ν * Eis ν f₁ g = H ν := by
    intro f₁ hf₁ g
    have hct := hT ω l hω hl hexc χ hχ Λ hΛ Eis U hEis hmer C hCa hC f₁ hf₁
    obtain ⟨W, hW, Hf, hHd, hHeq, -⟩ := hP K n r A D c hOpen hπ hA σ hσ ε ω l hω hl Eis U hEis hmer
      0 C (fun _ => 1) hCa analyticAt_const (Eventually.frequently (Eventually.of_forall
        fun _ => one_ne_zero)) f₁ hf₁ (by
          obtain ⟨W, hW, hWg⟩ := hct
          refine ⟨W, hW, fun g => ?_⟩
          obtain ⟨H, hHd, hHeq⟩ := hWg g
          exact ⟨H, hHd, fun ν hν _ => by simpa only [div_one] using hHeq ν hν⟩)
    refine ⟨fun ν => Hf ν g, ?_, ?_⟩
    · exact Langlands.Analysis.SeveralComplex.analyticAt_of_differentiableOn isOpen_interior
        ((hHd g).mono interior_subset) (mem_interior_iff_mem_nhds.mpr hW)
    · filter_upwards [hW] with ν hνW hνU
      simpa only [div_one] using hHeq g ν ⟨hνW, hνU⟩ one_ne_zero
  exact hθ.rightTranslation_eq_of_limitEquivariance hE hω hl hexc hΛm hEis hmer hCa hC hH hf
    (rightTranslation_mem_kpEisensteinSections D c hOpen hπ hA σ hσ hf h)

/-- At an exceptional point, given the principle of the constant term, the holomorphy of the
normalized constant term and the equivariance of normalized limits: for every residue `θ` of the
continued Eisenstein series and every map `Ĩ` with `borelConstantTerm (θ f) = Ĩ f` on the
sections, `Ĩ` commutes with right translations on the sections, and `θ f = 0` implies
`Ĩ f = 0`. -/
theorem IsKPExceptionalResidue.longResidue_rightTranslation_of_constantTermPrinciple [Finite A]
    (hP : KPEisensteinConstantTermPrincipleStatement.{u, w})
    (hT : KPExceptionalConstantTermHolomorphyProperties D c hOpen hπ hA σ hσ ε)
    (hE : KPEisensteinLimitEquivarianceProperties D c hOpen hπ hA σ hσ ε)
    {ω : kpPowerCenterPreimage D c →* ℂˣ} {l : Fin r → ℝ}
    (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
    (hexc : IsKPAdelicExceptionalCharacter D c ω)
    {χ : Fin r → Fin r → HeckeCharacter K}
    (hχ : ∀ i j : Fin r, i < j → IsKPRootPowerHeckeCharacter D c ω i j (χ i j))
    {Λ : Fin r → Fin r → ℂ → ℂ} (hΛ : ∀ i j : Fin r, i < j → (χ i j).IsCompletedLFunction (Λ i j))
    {Eis : (Fin r → ℂ) → (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ}
    {U : Set (Fin r → ℂ)}
    (hEis : ∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
      ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω,
      ∀ F : (Fin r → ℂ) → D.cocycle.Extension → ℂ,
        IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F →
        Eis ν f = kpEisensteinSeries D σ (F ν))
    (hmer : ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω, ∀ g : D.cocycle.Extension,
      IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Eis ν f g) U)
    {θ Ĩ : (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ}
    (hθ : IsKPExceptionalResidue D (kpEisensteinSections D c σ hOpen hπ hA hσ ω) Λ Eis U θ)
    (hct : ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω,
      (letI := D.adelicTopology
       borelConstantTerm (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) (θ f)) = Ĩ f)
    {f : D.cocycle.Extension → ℂ} (hf : f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω) :
    (∀ h : D.cocycle.Extension,
      Ĩ (Whittaker.rightTranslation ℂ D.cocycle.Extension h f) =
        Whittaker.rightTranslation ℂ D.cocycle.Extension h (Ĩ f)) ∧
      (θ f = 0 → Ĩ f = 0) := by
  let := D.adelicTopology
  exact borelConstantTerm_comparison_of_rightTranslation
    (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ)
    (S := (kpEisensteinSections D c σ hOpen hπ hA hσ ω : Set (D.cocycle.Extension → ℂ)))
    (fun f₁ hf₁ h => rightTranslation_mem_kpEisensteinSections D c hOpen hπ hA σ hσ hf₁ h)
    (fun f₁ hf₁ h => hθ.rightTranslation_eq_of_constantTermPrinciple hP hT hE hω hl hexc hχ hΛ
      hEis hmer hf₁ h)
    hct hf

variable (D c hOpen hπ hA σ hσ ε) in
/-- The equivariance of the normalized long intertwining limit at the exceptional points, on the
cover given by `D` with the lift `σ` of the rational points, from the principle of the constant
term, the holomorphy of the normalized constant term and the equivariance of normalized limits.
Let `A` be finite. For every exceptional quasicharacter `ω` of `kpPowerCenterPreimage D c`
extending `ε`, with real exponent `λ`, root characters `χ i j` and their completed L-functions
`Λ i j`, let `Eis ν f` and the open set `U` satisfy the defining properties of the continued
Eisenstein series. Let `θ` be a residue of `Eis` and `Ĩ` a map with
`borelConstantTerm (θ f) = Ĩ f` for every `f ∈ 𝓕₀(ω)`. Then for every `f ∈ 𝓕₀(ω)`,
`Ĩ (R(h) f) = R(h) (Ĩ f)` for every `h` in the cover, `R` denoting right translation, and
`θ f = 0` implies `Ĩ f = 0`. -/
def KPExceptionalLongResidueEquivariance : Prop :=
  Finite A → KPEisensteinConstantTermPrincipleStatement.{u, w} →
  KPExceptionalConstantTermHolomorphyProperties D c hOpen hπ hA σ hσ ε →
  KPEisensteinLimitEquivarianceProperties D c hOpen hπ hA σ hσ ε →
  ∀ (ω : kpPowerCenterPreimage D c →* ℂˣ) (l : Fin r → ℝ),
    IsKPEisensteinCharacter D c σ ε ω → IsKPEisensteinExponent D c ω l →
    IsKPAdelicExceptionalCharacter D c ω →
    ∀ χ : Fin r → Fin r → HeckeCharacter K,
      (∀ i j : Fin r, i < j → IsKPRootPowerHeckeCharacter D c ω i j (χ i j)) →
    ∀ Λ : Fin r → Fin r → ℂ → ℂ, (∀ i j : Fin r, i < j → (χ i j).IsCompletedLFunction (Λ i j)) →
    ∀ (Eis : (Fin r → ℂ) → (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ)
      (U : Set (Fin r → ℂ)),
      (∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
        ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω,
        ∀ F : (Fin r → ℂ) → D.cocycle.Extension → ℂ,
          IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F →
          Eis ν f = kpEisensteinSeries D σ (F ν)) →
      (∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω, ∀ g : D.cocycle.Extension,
        IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Eis ν f g) U) →
      ∀ θ Ĩ : (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ,
        IsKPExceptionalResidue D (kpEisensteinSections D c σ hOpen hπ hA hσ ω) Λ Eis U θ →
        (∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω,
          (letI := D.adelicTopology
           borelConstantTerm (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) (θ f)) =
            Ĩ f) →
        ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω,
          (∀ h : D.cocycle.Extension,
            Ĩ (Whittaker.rightTranslation ℂ D.cocycle.Extension h f) =
              Whittaker.rightTranslation ℂ D.cocycle.Extension h (Ĩ f)) ∧
          (θ f = 0 → Ĩ f = 0)

variable (D c hOpen hπ hA σ hσ ε) in
/-- The equivariance of the normalized long intertwining limit at the exceptional points follows
from the principle of the constant term, the holomorphy of the normalized constant term and the
equivariance of normalized limits. -/
theorem kpExceptionalLongResidueEquivariance :
    KPExceptionalLongResidueEquivariance D c hOpen hπ hA σ hσ ε := by
  intro _ hP hT hE ω l hω hl hexc χ hχ Λ hΛ Eis U hEis hmer θ Ĩ hθ hct f hf
  exact hθ.longResidue_rightTranslation_of_constantTermPrinciple hP hT hE hω hl hexc hχ hΛ hEis
    hmer hct hf

end Properties

end Langlands.KazhdanPatterson

import Langlands.Covering.KazhdanPatterson.KPThetaSemilocalWhittakerFactorizationReduction
import Langlands.Covering.KazhdanPatterson.KPThetaWhittakerCriteriaPartB
import Langlands.Covering.KazhdanPatterson.KPThetaFiniteComponentKFiniteStatement
import Langlands.Covering.KazhdanPatterson.KPThetaSemilocalWhittakerRankOneKFiniteStatement
import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueKFiniteStatement
import Langlands.Covering.KazhdanPatterson.KPThetaWhittakerCriteriaKFiniteStatement

/-! # Whittaker criteria for compact-finite residues

This version of the argument of Theorem II.2.5 works with a single residue on
archimedean compact-finite sections. The two local-to-global steps use the same
isotypy and tensor evaluation arguments as `KPThetaWhittakerCriteriaPartA`,
`KPThetaSemilocalWhittakerFactorizationReduction` and `KPThetaWhittakerCriteriaPartB`.
-/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open Filter _root_.MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.Covering.CentralCover
open Langlands.GeneralLinear Langlands.Automorphic NumberField Langlands.Analysis.Meromorphic
open IsDedekindDomain KTheory HarmonicAnalysis GlobalClassFieldTheory.Reciprocity
open Langlands.Global.HeckeFunctionalEquation
open NormalizedTwoCocycle.Extension (projection)
open scoped Manifold TensorProduct RestrictedProduct

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

universe u

section Cover

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty) {r : ℕ} (c : ℤ)
  (hc : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (r + 1) (placeCompletion K v)).ker ≤
      Subgroup.center (TypeASteinbergGroup (r + 1) (placeCompletion K v)))
  (ρ : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (r + 1) (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1 + 1)) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1 + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : KTheory.NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)

set_option hygiene false in
local notation "D₀" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs

variable [∀ v, TopologicalSpace ((D₀).localCocycle v).Extension]
  [∀ v, IsTopologicalGroup ((D₀).localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen ((D₀).liftedLevel v : Set ((D₀).localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection ((D₀).localCocycle v)))
  (σ : RationalGL K (r + 1) →* (D₀).cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D₀ (σ γ) = AdelicGL.rational K (r + 1) γ)

set_option hygiene false in
local notation "hA" => (fun a : rootsOfUnity n K =>
  Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property))

set_option hygiene false in
local notation "𝒰" => kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σ hA hσ

set_option hygiene false in
local notation "𝓕" => kpArchimedeanFiniteEisensteinSections D₀ σ c hOpen hπ hA hσ ω

variable
    (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε) [CompactSpace (AdeleQuotient K)]
    (hcoeff : ∀ (w : KTheory.NumberFieldPlace K) (α : TypeARoot (r + 1 + 1))
      (a b : (placeCompletion K w)ˣ),
      ρ w (typeASteinbergDefect α a b) = (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ w a b)⁻¹)
    (hfin : KPThetaFiniteComponentKFiniteProperties hζ c hc ρ hJ s hs hOpen hπ σ hσ ε hε)
    (ω : kpPowerCenterPreimage D₀ c →* ℂˣ) (l : Fin (r + 1) → ℝ)
    (hω : IsKPEisensteinCharacter D₀ c σ ε ω) (hl : IsKPEisensteinExponent D₀ c ω l)
    (hωe : IsKPAdelicExceptionalCharacter D₀ c ω)
    (χ : Fin (r + 1) → Fin (r + 1) → HeckeCharacter K)
    (hχ : ∀ i j : Fin (r + 1), i < j → IsKPRootPowerHeckeCharacter D₀ c ω i j (χ i j))
    (Λ : Fin (r + 1) → Fin (r + 1) → ℂ → ℂ)
    (hΛ : ∀ i j : Fin (r + 1), i < j → (χ i j).IsCompletedLFunction (Λ i j))
    (Eis : (Fin (r + 1) → ℂ) → ((D₀).cocycle.Extension → ℂ) → (D₀).cocycle.Extension → ℂ)
    (U : Set (Fin (r + 1) → ℂ))
    (hEis : ∀ ν : Fin (r + 1) → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
      ∀ f ∈ 𝓕,
      ∀ F : (Fin (r + 1) → ℂ) → (D₀).cocycle.Extension → ℂ,
        IsFlatBorelFamily (kpNumberFieldAdelicProjection D₀) f F →
        Eis ν f = kpEisensteinSeries D₀ σ (F ν))
    (hmero : ∀ f ∈ 𝓕, ∀ g : (D₀).cocycle.Extension,
      IsMeromorphicOn 𝓘(ℂ, Fin (r + 1) → ℂ) (fun ν => Eis ν f g) U)
    (θ : ((D₀).cocycle.Extension → ℂ) → (D₀).cocycle.Extension → ℂ)
    (hθ : IsKPExceptionalResidue D₀ (𝓕) Λ Eis U θ)
    (hsm : ∀ f ∈ 𝓕, IsKPSmoothMetaplecticForm D₀ σ ε (θ f))

/-- Both Whittaker criteria for the given map on compact-finite sections at `ω`. -/
def KPWhittakerCriteriaForKFiniteResidue : Prop :=
    ((∀ v : HeightOneSpectrum (𝓞 K), HeightOneSpectrum.adicAbv K v (n : K) = 1 →
        KPFinitePlaceWhittakerRankSatisfies hζ c hc ρ hJ s hs ε hε ω v (0 < ·)) →
      ∀ ψ : AddChar (Adeles K) Circle, Continuous ψ →
        (∀ a : K, ψ (algebraMap K (Adeles K) a) = 1) → (∃ x, ψ x ≠ 1) →
        ∃ f₀ ∈ 𝓕,
          (letI := (D₀).adelicTopology
           borelWhittakerCoefficient (kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σ
              hA hσ) ψ
              (θ f₀)) ≠ 0) ∧
    ((∀ v : HeightOneSpectrum (𝓞 K), HeightOneSpectrum.adicAbv K v (n : K) = 1 →
        KPFinitePlaceWhittakerRankSatisfies hζ c hc ρ hJ s hs ε hε ω v (· = 1)) →
      ∀ v : HeightOneSpectrum (𝓞 K),
        KPFinitePlaceWhittakerRankSatisfies hζ c hc ρ hJ s hs ε hε ω v (· = 1))

section Residue

include hcoeff hfin hsm hω hl hωe hχ hΛ hEis hmero hθ

set_option maxHeartbeats 400000 in
private theorem compactFiniteWhittakerNonvanishing
    (hWh : ∀ v : HeightOneSpectrum (𝓞 K), HeightOneSpectrum.adicAbv K v (n : K) = 1 →
      KPFinitePlaceWhittakerRankSatisfies hζ c hc ρ hJ s hs ε hε ω v (0 < ·))
    (ψ : AddChar (Adeles K) Circle) (hψc : Continuous ψ)
    (hψK : ∀ a : K, ψ (algebraMap K (Adeles K) a) = 1) (hψ1 : ∃ x, ψ x ≠ 1) :
    ∃ f₀ ∈ 𝓕,
      (letI := (D₀).adelicTopology
       borelWhittakerCoefficient (kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σ hA hσ) ψ
          (θ f₀)) ≠ 0 := by
  obtain ⟨v, hv⟩ := exists_adicAbv_natCast_eq_one (K := K) n
  have hreal := kpFinitePlaceIrreducibleRealization_of_exceptional hζ c hc ρ hJ s hs ε hε
    hOpen hcoeff ω hω.1 hω.2.1 hωe v (hπ (.inl v))
  obtain ⟨Dv, hDv, P, hP, g, hg, μ, hμ, I, hI, hirr⟩ := hreal
  have hn := kpFinitePlace_natCast_ne_zero (K := K) (n := n) v
  obtain ⟨ψv⟩ := Langlands.HarmonicAnalysis.nonempty_unitaryAdditiveCharacter
    (HeightOneSpectrum.adicAbv K v).Completion
  have hrank0 := hWh v hv Dv hDv P hP g hg μ hμ
  have hiso0 := hfin ω l hω hl hωe χ hχ Λ hΛ Eis U hEis hmero θ hθ v Dv hDv P hP g hg μ hμ
  with_reducible have hrank := hrank0 I hI ψv
  with_reducible have hiso := hiso0 I hI
  have hne := fun h => hrank.ne' (Submodule.rank_eq_zero.mpr h)
  have hCusp : KPWhittakerCuspidalPieceStatement.{u} := kpWhittakerCuspidalPiece
  unfold KPWhittakerCuspidalPieceStatement at hCusp
  with_reducible
    have hcusp := hCusp _ _ _ _ _ _ _ _ _ hne
  have hθc := fun f (hf : f ∈ 𝓕) => (hsm f hf).1
  have hθs : ∀ f ∈ 𝓕, ∀ γ e,
      θ f (σ γ * e) = θ f e := fun f hf => (hsm f hf).2.2.1
  have hp : ∀ a : rootsOfUnity n K, a ^ n = 1 := hA
  let sections := 𝓕
  with_reducible
    have hmain := exists_borelWhittakerCoefficient_ne_zero_of_isRightTranslationIsotypic hζ v
      c hc ρ hJ s hs hOpen hπ σ hσ hp Dv _ (submodule_eq_top_of_isIrreducible hirr) hcusp
      sections θ
      (fun f hf => hθc f (SetLike.mem_coe.mp hf))
      (fun f hf => hθs f (SetLike.mem_coe.mp hf)) hiso ψ hψc hψK hψ1
  obtain ⟨f, hf, hf0⟩ := hmain
  exact ⟨f, SetLike.mem_coe.mp hf, hf0⟩

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4096 in
private theorem compactFiniteWhittakerFactorization
    (hrank : KPThetaSemilocalWhittakerRankOneKFiniteProperties hζ c hc ρ hJ s hs ε hε hOpen hπ σ hσ) :
    (∀ v : HeightOneSpectrum (𝓞 K), HeightOneSpectrum.adicAbv K v (n : K) = 1 →
        KPFinitePlaceWhittakerRankSatisfies hζ c hc ρ hJ s hs ε hε ω v (· = 1)) →
    ∀ S : Finset (HeightOneSpectrum (𝓞 K)),
      (∀ v : HeightOneSpectrum (𝓞 K), HeightOneSpectrum.adicAbv K v (n : K) ≠ 1 → v ∈ S) →
    ∀ (R : ∀ v : S, KPFinitePlaceRealization hζ c hc ρ hJ s hs ε hε ω v)
      (ψ : AddChar (Adeles K) Circle), Continuous ψ →
      (∀ a : K, ψ (algebraMap K (Adeles K) a) = 1) → (∃ x, ψ x ≠ 1) →
    ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module ℂ M)
      (Φ : (KPRealizationTensorSpace R) ⊗[ℂ] M →ₗ[ℂ] ((D₀).cocycle.Extension → ℂ))
      (L : Module.Dual ℂ (KPRealizationTensorSpace R))
      (c' : (D₀).cocycle.Extension → M → ℂ),
      Function.Injective Φ ∧
      LinearMap.range Φ = Submodule.span ℂ
        (θ '' 𝓕) ∧
      (∀ (v : S) (g : (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ).Extension)
        (x : (KPRealizationTensorSpace R) ⊗[ℂ] M) (e : (D₀).cocycle.Extension),
        Φ (TensorProduct.map (kpRealizationTensorRep R v g) LinearMap.id x) e =
          Φ x (e * WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs g)) ∧
      (∀ (v : HeightOneSpectrum (𝓞 K)) (hv : v ∈ S),
        ∃ ψv : UnitaryAdditiveCharacter (HeightOneSpectrum.adicAbv K v).Completion,
          L ∈ kpWhittakerFunctionals (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ)
            (R ⟨v, hv⟩).Dv (kpFinitePlace_natCast_ne_zero v) ψv
            (kpRealizationTensorRep R ⟨v, hv⟩)) ∧
      ∀ e : (D₀).cocycle.Extension,
        (∀ v ∈ S, (D₀).placeCoordinate (.inl v : KTheory.NumberFieldPlace K) e = 1) →
        ∀ (y : KPRealizationTensorSpace R) (m : M),
          (letI := (D₀).adelicTopology
           borelWhittakerCoefficient (kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σ
              hA hσ) ψ (Φ (y ⊗ₜ m)) e) = L y * c' e m := by
  classical
  intro hb S hS R ψ hψc hψK hψnt
  let := (D₀).adelicTopology
  have := (D₀).adelic_isTopologicalGroup hOpen
  let W : Submodule ℂ ((D₀).cocycle.Extension → ℂ) :=
    Submodule.span ℂ (θ '' 𝓕)
  let ρS : ∀ v : S, Representation ℂ (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ).Extension
      (R v).space.obj := fun v => (R v).rep
  let πS : ∀ v : S, Representation ℂ (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ).Extension
      ((D₀).cocycle.Extension → ℂ) :=
    fun v => kpFinitePlaceRightTranslation (hζ := hζ) (c := c) (hJ := hJ) (hs := hs) v.1
  have hirr : ∀ v : S, (ρS v).IsIrreducible := fun v =>
    (R v).isIrreducible_rep hζ c hc ρ hJ s hs hcoeff hωe
  have hSchur : ∀ v : S, ∀ φ : (ρS v).IntertwiningMap (ρS v),
      ∃ a : ℂ, φ = a • Representation.IntertwiningMap.id (ρS v) := fun v =>
    (R v).exists_eq_smul_id hζ c hc ρ hJ s hs hcoeff hωe
  have hcomm : RestrictedTensor.CyclicEvaluation.Commuting πS :=
    commuting_kpFinitePlaceRightTranslation S
  have hiso : ∀ v : S, W ≤ ⨆ T ∈ TensorIsotypy.factorIntertwiners ρS πS W v, LinearMap.range T := by
    intro v
    have hlocal := hfin ω l hω hl hωe χ hχ Λ hΛ Eis U hEis hmero θ hθ v.1 (R v).Dv
      (R v).isHomeomorph (R v).P (R v).centralCharacter_eq (R v).g (R v).hg (R v).μ
      (R v).isHaarMeasure
    have htype := hlocal (by with_reducible_and_instances exact (R v).I)
      (by with_reducible_and_instances exact (R v).hasIntegral)
    with_reducible_and_instances
      exact KPFinitePlaceRealization.le_iSup_factorIntertwiners hζ c hc ρ hJ s hs R v W htype
  let M := TensorIsotypy.jointIntertwiners ρS πS W
  let mMap (m : M) : KPRealizationTensorSpace R →ₗ[ℂ] ((D₀).cocycle.Extension → ℂ) := m.1
  have hmMap (m : M) (y : KPRealizationTensorSpace R) : mMap m y ∈ W := m.2.1 y
  have hTint : ∀ (m : M) (v : S)
      (g : (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ).Extension)
      (y : KPRealizationTensorSpace R),
      mMap m (kpRealizationTensorRep R v g y) =
        Whittaker.rightTranslation ℂ (D₀).cocycle.Extension
          (WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs g) (mMap m y) := by
    intro m v g y
    have hslot := kpRealizationTensorRep_eq_slotRep R v
    have hm := m.2.2 v g y
    exact (congrArg (fun p => mMap m (p g y)) hslot).trans hm
  let Ψ : UnitaryAdditiveCharacter (Adeles K) :=
    { toAddChar := ψ
      continuous_toFun := hψc
      nontrivial := fun h => by
        obtain ⟨x, hx⟩ := hψnt
        exact hx (by rw [h]; rfl) }
  have hdiag : ∀ k : K, Ψ (diagonal K k) = 1 := hψK
  obtain ⟨L₀, hL₀⟩ := hrank ω l hω hl hωe χ hχ Λ hΛ Eis U hEis hmero θ hθ hb S hS R ψ hψc hψK hψnt
  have hRankM (m : M) (e : (D₀).cocycle.Extension)
      (he : ∀ v ∈ S, (D₀).placeCoordinate (.inl v : KTheory.NumberFieldPlace K) e = 1) :
      ∃ b : ℂ, ∀ y : KPRealizationTensorSpace R,
        borelWhittakerCoefficient 𝒰 ψ (mMap m y) e = b * L₀ y := by
    have h := hL₀ (mMap m) (by with_reducible_and_instances exact hmMap m)
      (by with_reducible_and_instances exact hTint m)
    with_reducible_and_instances exact h e he
  have hWC : W ≤ continuousRationalInvariantFunctions σ := by
    rw [Submodule.span_le]
    rintro _ ⟨f, hf, rfl⟩
    have H := hsm f hf
    exact ⟨H.1, H.2.2.1⟩
  have hWhit : ∀ (m : M) (e : (D₀).cocycle.Extension) (v : HeightOneSpectrum (𝓞 K))
      (hv : v ∈ S), (D₀).placeCoordinate (.inl v) e = 1 →
      ∀ (x : kpWhittakerSubgroup (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ)
        (R ⟨v, hv⟩).Dv (kpFinitePlace_natCast_ne_zero v)) (y : KPRealizationTensorSpace R),
      borelWhittakerCoefficient 𝒰 ψ (mMap m (kpRealizationTensorRep R ⟨v, hv⟩ x.val y)) e =
        (kpWhittakerCharacter (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ)
          (R ⟨v, hv⟩).Dv (kpFinitePlace_natCast_ne_zero v) (kpFiniteLocalAdditiveCharacter Ψ hdiag v) x : ℂ) *
          borelWhittakerCoefficient 𝒰 ψ (mMap m y) e := by
    intro m e v hv he x y
    exact borelWhittakerCoefficient_kpRealizationTensorRep hζ c hc ρ hJ s hs hOpen hπ σ hσ R Ψ hdiag
      (mMap m) (fun y => hWC (hmMap m y)) (hTint m) e v hv he x y
  obtain ⟨L, hLW, hLfac⟩ : ∃ L : Module.Dual ℂ (KPRealizationTensorSpace R),
      (∀ (v : HeightOneSpectrum (𝓞 K)) (hv : v ∈ S),
        L ∈ kpWhittakerFunctionals (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ)
          (R ⟨v, hv⟩).Dv (kpFinitePlace_natCast_ne_zero v) (kpFiniteLocalAdditiveCharacter Ψ hdiag v)
          (kpRealizationTensorRep R ⟨v, hv⟩)) ∧
      ∀ (m : M) (e : (D₀).cocycle.Extension),
        (∀ v ∈ S, (D₀).placeCoordinate (.inl v : KTheory.NumberFieldPlace K) e = 1) →
        ∃ c'' : ℂ, ∀ y, borelWhittakerCoefficient 𝒰 ψ (mMap m y) e = L y * c'' := by
    by_cases hdeg : ∃ (m : M) (e : (D₀).cocycle.Extension)
        (_ : ∀ v ∈ S, (D₀).placeCoordinate (.inl v : KTheory.NumberFieldPlace K) e = 1)
        (y : KPRealizationTensorSpace R), borelWhittakerCoefficient 𝒰 ψ (mMap m y) e ≠ 0
    · obtain ⟨m₀, e₀, he₀, y₀, hy₀⟩ := hdeg
      let c₀ := Classical.choose (hRankM m₀ e₀ he₀)
      have hc₀ := Classical.choose_spec (hRankM m₀ e₀ he₀)
      have hc₀ne : c₀ ≠ 0 := by
        intro hc
        have hprod : c₀ * L₀ y₀ = 0 := by rw [hc, zero_mul]
        exact hy₀ ((hc₀ y₀).trans hprod)
      refine ⟨L₀, fun v hv => ?_, fun m e he => ?_⟩
      · apply (mem_kpWhittakerFunctionals _ _ _ _ _ L₀).2
        intro x y
        have h1 := hc₀ (kpRealizationTensorRep R ⟨v, hv⟩ x.val y)
        rw [hWhit m₀ e₀ v hv (he₀ v hv) x y, hc₀ y] at h1
        apply mul_left_cancel₀ hc₀ne
        exact h1.symm.trans (mul_left_comm _ _ _)
      · exact ⟨Classical.choose (hRankM m e he),
          fun y => (Classical.choose_spec (hRankM m e he) y).trans (mul_comm _ _)⟩
    · refine ⟨0, fun v hv => Submodule.zero_mem _, fun m e he => ⟨0, fun y => ?_⟩⟩
      rw [mul_zero]
      by_contra hne
      exact hdeg ⟨m, e, he, y, hne⟩
  let Φ : (KPRealizationTensorSpace R) ⊗[ℂ] M →ₗ[ℂ] ((D₀).cocycle.Extension → ℂ) :=
    TensorIsotypy.jointEval ρS πS W
  have hΦ (y : KPRealizationTensorSpace R) (m : M) : Φ (y ⊗ₜ m) = mMap m y :=
    TensorIsotypy.jointEval_tmul ρS πS W y m
  refine ⟨M, inferInstance, inferInstance, Φ, L,
    fun e m => if h : (∀ v ∈ S, (D₀).placeCoordinate (.inl v : KTheory.NumberFieldPlace K) e = 1)
      then Classical.choose (hLfac m e h) else 0,
    TensorIsotypy.jointEval_injective hcomm hSchur, TensorIsotypy.range_jointEval hcomm hSchur hiso,
    ?_, fun v hv => ⟨kpFiniteLocalAdditiveCharacter Ψ hdiag v, hLW v hv⟩, ?_⟩
  · intro v g x e
    induction x using TensorProduct.inductionOn with
    | tmul y m =>
      simp only [TensorProduct.map_tmul, LinearMap.id_apply, hΦ]
      exact congrFun (hTint m v g y) e
    | add a b ha hb =>
      simp only [map_add, Pi.add_apply]
      exact congrArg₂ (· + ·) ha hb
  · intro e he y m
    simpa only [hΦ, dite_eq_left he] using Classical.choose_spec (hLfac m e he) y

set_option maxHeartbeats 400000 in
set_option maxRecDepth 6000 in
/-- The two conclusions of Theorem II.2.5 for a smooth automorphic residue on
archimedean compact-finite sections, from finite isotypy and semilocal rank one. -/
theorem kpCompletionWhittakerCriteria
    (hrank : KPThetaSemilocalWhittakerRankOneKFiniteProperties hζ c hc ρ hJ s hs ε hε hOpen hπ σ hσ) :
    KPWhittakerCriteriaForKFiniteResidue hζ c hc ρ hJ s hs hOpen hπ σ hσ ε hε ω θ := by
  have hpartA := compactFiniteWhittakerNonvanishing hζ c hc ρ hJ s hs hOpen hπ σ hσ ε hε
    hcoeff hfin ω l hω hl hωe χ hχ Λ hΛ Eis U hEis hmero θ hθ hsm
  refine ⟨hpartA, fun hWh v => ?_⟩
  by_cases hv : HeightOneSpectrum.adicAbv K v (n : K) = 1
  · exact hWh v hv
  intro Dv hDv P hP g hg
  dsimp only
  intro μ hμ I hI ψv
  classical
  have hfinS := finite_setOf_adicAbv_natCast_ne_one (K := K) (NeZero.ne n)
  let S : Finset (HeightOneSpectrum (𝓞 K)) := hfinS.toFinset
  have hS : ∀ w : HeightOneSpectrum (𝓞 K), HeightOneSpectrum.adicAbv K w (n : K) ≠ 1 → w ∈ S :=
    fun w hw => hfinS.mem_toFinset.2 hw
  have hvS : v ∈ S := hS v hv
  let R₀ : KPFinitePlaceRealization hζ c hc ρ hJ s hs ε hε ω v := by
    with_reducible exact ⟨Dv, hDv, P, hP, g, hg, μ, hμ, I, hI⟩
  let Rw : ∀ w : HeightOneSpectrum (𝓞 K), KPFinitePlaceRealization hζ c hc ρ hJ s hs ε hε ω w :=
    fun w => Classical.choice (nonempty_kpFinitePlaceRealization_of_irreducible hζ c hc ρ hJ s hs
      ε hε (kpFinitePlaceIrreducibleRealization_of_exceptional hζ c hc ρ hJ s hs ε hε hOpen hcoeff
        ω hω.1 hω.2.1 hωe w (hπ (.inl w))))
  let R : ∀ w : S, KPFinitePlaceRealization hζ c hc ρ hJ s hs ε hε ω w :=
    fun w => if h : (w : HeightOneSpectrum (𝓞 K)) = v then h ▸ R₀ else Rw w
  have hR : R ⟨v, hvS⟩ = R₀ := dite_eq_left_of_eq_true (eq_true rfl)
  have hWh' : ∀ w : HeightOneSpectrum (𝓞 K), HeightOneSpectrum.adicAbv K w (n : K) = 1 →
      KPFinitePlaceWhittakerRankSatisfies hζ c hc ρ hJ s hs ε hε ω w (0 < ·) := fun w hw =>
    (hWh w hw).mono hζ c hc ρ hJ s hs ε hε
      (fun (x : Cardinal.{u}) (hx : x = 1) => by rw [hx]; exact zero_lt_one)
  have hψc := CuspidalWhittaker.continuous_adelicCharacter K
  have hψK := CuspidalWhittaker.adelicCharacter_algebraMap (K := K)
  have hψ1 := CuspidalWhittaker.exists_adelicCharacter_ne_one K
  have hex₀ := hpartA hWh' (CuspidalWhittaker.adelicCharacter K) hψc hψK hψ1
  obtain ⟨f₀, hf₀, hW₀⟩ := hex₀
  have hfac' := compactFiniteWhittakerFactorization hζ c hc ρ hJ s hs hOpen hπ σ hσ ε hε
    hcoeff hfin ω l hω hl hωe χ hχ Λ hΛ Eis U hEis hmero θ hθ hsm hrank hWh S hS R
    (CuspidalWhittaker.adelicCharacter K) hψc hψK hψ1
  obtain ⟨M, _, _, Φ, L, c', hinj, hrange, hΦπ, hL, hfacW⟩ := hfac'
  have hTc : ∀ f ∈ θ '' 𝓕,
      @Continuous _ _ (D₀).adelicTopology _ f := by
    rintro _ ⟨f, hf, rfl⟩
    exact (hsm f hf).1
  have hTs : ∀ f ∈ θ '' 𝓕,
      ∀ γ e, f (σ γ * e) = f e := by
    rintro _ ⟨f, hf, rfl⟩
    exact (hsm f hf).2.2.1
  set_option maxRecDepth 20000 in
  have key := rank_kpWhittakerFunctionals_eq_one_of_range_eq_span hOpen hπ σ hσ hA R ⟨v, hvS⟩
    (CuspidalWhittaker.adelicCharacter K) hψc hψK hψ1
    (θ '' 𝓕) hTc hTs
    ⟨θ f₀, ⟨f₀, hf₀, rfl⟩, hW₀⟩ Φ hinj hrange hΦπ L hL c' hfacW R₀ hR ψv
  with_reducible exact key

end Residue

include hcoeff hfin in
/-- The residue theorem supplies smoothness on the compact-finite submodule. -/
theorem kpThetaWhittakerCriteriaKFiniteProperties_of_inputs
    (hres : KPExceptionalResidueKFiniteProperties D₀ c hOpen hπ hA σ hσ ε)
    (hrank : KPThetaSemilocalWhittakerRankOneKFiniteProperties hζ c hc ρ hJ s hs ε hε hOpen hπ σ hσ) :
    KPThetaWhittakerCriteriaKFiniteProperties hζ c hc ρ hJ s hs ε hε hOpen hπ σ hσ := by
  intro ω l hω hl hexc χ hχ Λ hΛ Eis U hEis hmero θ hθ
  have hmem : ∀ f : (D₀).cocycle.Extension → ℂ,
      f ∈ 𝓕 ↔ f ∈ kpEisensteinSections D₀ c σ hOpen hπ hA hσ ω ∧
        IsInfiniteSubgroupFinite (kpCoverProjection D₀) (kpArchimedeanCompact K (r + 1)) f :=
    fun _ => mem_kpArchimedeanFiniteEisensteinSections D₀ σ c hOpen hπ hA hσ
  have hauto := (hres ω l hω hl hexc χ hχ Λ hΛ Eis U
    (fun ν hν f hf => hEis ν hν f ((hmem f).mpr hf))
    (fun f hf => hmero f ((hmem f).mpr hf))).2 θ
    (fun f hf => hθ f ((hmem f).mpr hf))
  exact kpCompletionWhittakerCriteria hζ c hc ρ hJ s hs hOpen hπ σ hσ ε hε hcoeff hfin
    ω l hω hl hexc χ hχ Λ hΛ Eis U hEis hmero θ hθ
    (fun f hf => (hauto f ((hmem f).mp hf)).1) hrank

end Cover

/-- The compact-finite form of Theorem II.2.5 from finite isotypy, the residue theorem
and semilocal rank one on the same sections. -/
theorem kpThetaWhittakerCriteriaKFinite_of_inputs
    (hfin : KPThetaFiniteComponentKFiniteStatement.{u})
    (hres : KPExceptionalResidueKFiniteStatement.{u})
    (hrank : KPThetaSemilocalWhittakerRankOneKFiniteStatement.{u}) :
    KPThetaWhittakerCriteriaKFiniteStatement.{u} := by
  intro K _ _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ ε hε
  exact kpThetaWhittakerCriteriaKFiniteProperties_of_inputs hζ c hc ρ hJ s hs hOpen hπ _ _ ε hε hcoeff
    (hfin K n hζ (r + 1) c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε)
    (hres K n hζ (r + 1) c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε)
    (hrank K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε)

end Langlands.KazhdanPatterson

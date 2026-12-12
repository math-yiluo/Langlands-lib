import Batteries.Tactic.OpenPrivate
import Langlands.Covering.KazhdanPatterson.BorelWhittakerInvariance
import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueRationalInvariance
import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueLimit
import Langlands.Covering.KazhdanPatterson.KPSemilocalWhittakerSpanning
import Langlands.Covering.KazhdanPatterson.KPThetaSemilocalWhittakerTransformation

/-! # Semilocal Whittaker factorization from finite components and rank one -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter _root_.MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Automorphic NumberField Langlands.Analysis.Meromorphic
open IsDedekindDomain KTheory HarmonicAnalysis GlobalClassFieldTheory.Reciprocity
open Langlands.Global.HeckeFunctionalEquation
open NormalizedTwoCocycle.Extension (projection)
open scoped Manifold TensorProduct RestrictedProduct

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

universe u

open private finitePlace_lift_and_character from
  Langlands.Covering.KazhdanPatterson.KPThetaSemilocalWhittakerTransformation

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

set_option hygiene false in
local notation "Sᵥ" => WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ

set_option hygiene false in
local notation "eᵥ" => WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs

set_option hygiene false in
local notation "jᵥ" => WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs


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

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
/-- On the given cover, the two representation-theoretic hypotheses suffice. -/
theorem kpThetaSemilocalWhittakerFactorizationProperties_of_components_rankOne
    (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε) [CompactSpace (AdeleQuotient K)]
    (hcoeff : ∀ (w : KTheory.NumberFieldPlace K) (α : TypeARoot (r + 1 + 1))
      (a b : (placeCompletion K w)ˣ),
      ρ w (typeASteinbergDefect α a b) = (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ w a b)⁻¹)
    (hfin : KPThetaFiniteComponentProperties hζ c hc ρ hJ s hs hOpen hπ σ hσ ε hε)
    (hrank : KPThetaSemilocalWhittakerRankOneProperties hζ c hc ρ hJ s hs ε hε hOpen hπ σ hσ) :
    KPThetaSemilocalWhittakerFactorizationProperties hζ c hc ρ hJ s hs ε hε hOpen hπ σ hσ := by
  classical
  intro ω l hω hl hexc χ hχ Λ hΛ Eis U hEis hmero θ hθ hb S hS R ψ hψc hψK hψnt
  let := (D₀).adelicTopology
  have := (D₀).adelic_isTopologicalGroup hOpen
  let W : Submodule ℂ ((D₀).cocycle.Extension → ℂ) :=
    Submodule.span ℂ (θ '' kpEisensteinSections D₀ c σ hOpen hπ hA hσ ω)
  let ρS : ∀ v : S, Representation ℂ (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ).Extension
      (R v).space.obj := fun v => (R v).rep
  let πS : ∀ v : S, Representation ℂ (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ).Extension
      ((D₀).cocycle.Extension → ℂ) :=
    fun v => kpFinitePlaceRightTranslation (hζ := hζ) (c := c) (hJ := hJ) (hs := hs) v.1
  have hirr : ∀ v : S, (ρS v).IsIrreducible := fun v =>
    (R v).isIrreducible_rep hζ c hc ρ hJ s hs hcoeff hexc
  have hSchur : ∀ v : S, ∀ φ : (ρS v).IntertwiningMap (ρS v),
      ∃ a : ℂ, φ = a • Representation.IntertwiningMap.id (ρS v) := fun v =>
    (R v).exists_eq_smul_id hζ c hc ρ hJ s hs hcoeff hexc
  have hcomm : RestrictedTensor.CyclicEvaluation.Commuting πS :=
    commuting_kpFinitePlaceRightTranslation S
  have hiso : ∀ v : S, W ≤ ⨆ T ∈ TensorIsotypy.factorIntertwiners ρS πS W v, LinearMap.range T := by
    intro v
    have hlocal := hfin ω l hω hl hexc χ hχ Λ hΛ Eis U hEis hmero θ hθ v.1 (R v).Dv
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
  obtain ⟨L₀, hL₀⟩ := hrank ω l hω hl hexc χ hχ Λ hΛ Eis U hEis hmero θ hθ hb S hS R ψ hψc hψK hψnt
  have hRankM (m : M) (e : (D₀).cocycle.Extension)
      (he : ∀ v ∈ S, (D₀).placeCoordinate (.inl v : KTheory.NumberFieldPlace K) e = 1) :
      ∃ b : ℂ, ∀ y : KPRealizationTensorSpace R,
        borelWhittakerCoefficient 𝒰 ψ (mMap m y) e = b * L₀ y := by
    have h := hL₀ (mMap m) (by with_reducible_and_instances exact hmMap m)
      (by with_reducible_and_instances exact hTint m)
    with_reducible_and_instances exact h e he
  have hWC (φ : (D₀).cocycle.Extension → ℂ) (hφ : φ ∈ W) : IsRationalInvariant σ φ := by
    as_aux_lemma =>
      have hfilter := neBot_nhdsWithin_kpExceptionalResidueDomain n
        (fun i j hij => (hΛ i j hij).1) (hmero 0 (Submodule.zero_mem _) 1).2.1
      have hrat := kpExceptionalResidueRationalInvariance D₀ c hOpen hπ hA σ hσ ω l Eis U Λ
        (fun ν hν f hf => hEis ν hν f hf _ (isFlatBorelFamily_flatBorelFamily _ f))
        hmero hfilter θ hθ
      induction hφ using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨f, hf, rfl⟩ := hx
        exact hrat f hf
      | zero => exact fun γ g => rfl
      | add x y _ _ hx hy =>
        intro γ g
        simp only [Pi.add_apply, hx γ g, hy γ g]
      | smul a x _ hx =>
        intro γ g
        simp only [Pi.smul_apply, hx γ g]
  have hWhit : ∀ (m : M) (e : (D₀).cocycle.Extension) (v : HeightOneSpectrum (𝓞 K))
      (hv : v ∈ S), (D₀).placeCoordinate (.inl v) e = 1 →
      ∀ (x : kpWhittakerSubgroup (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ)
        (R ⟨v, hv⟩).Dv (kpFinitePlace_natCast_ne_zero v)) (y : KPRealizationTensorSpace R),
      borelWhittakerCoefficient 𝒰 ψ (mMap m (kpRealizationTensorRep R ⟨v, hv⟩ x.val y)) e =
        (kpWhittakerCharacter (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ)
          (R ⟨v, hv⟩).Dv (kpFinitePlace_natCast_ne_zero v) (kpFiniteLocalAdditiveCharacter Ψ hdiag v) x : ℂ) *
          borelWhittakerCoefficient 𝒰 ψ (mMap m y) e := by
    intro m e v hv he x y
    as_aux_lemma =>
      obtain ⟨Lft, _, hL, hLrat⟩ := exists_continuous_compatibleBorelLift D₀ hOpen hπ hA σ hσ
      obtain ⟨q, hq, hχq⟩ := finitePlace_lift_and_character hζ c hc ρ hJ s hs hOpen hπ σ hσ v Ψ hdiag
        (R ⟨v, hv⟩).Dv Lft hL x
      have hcomm' : e * jᵥ x.val = jᵥ x.val * e :=
        RestrictedProductCocycleData.mul_localEmbedding_comm_of_placeCoordinate_eq_one D₀ he
          ((WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs).symm x.val)
      rw [hTint m ⟨v, hv⟩ x.val y]
      change borelWhittakerCoefficient 𝒰 ψ (fun t => mMap m y (t * jᵥ x.val)) e = _
      rw [borelWhittakerCoefficient_mul_right, hcomm', ← hq, ← hχq]
      exact borelWhittakerCoefficient_lift_mul 𝒰 ψ hψc hψK Lft hL (mMap m y)
        (fun p e' => by rw [hLrat]; exact hWC _ (hmMap m y) _ e') q e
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

end Cover

/-- The factorization implication with only finite components and rank one as inputs. -/
def KPThetaSemilocalWhittakerFromComponents : Prop :=
  KPThetaFiniteComponentStatement.{u} → KPThetaSemilocalWhittakerRankOneStatement.{u} →
    KPThetaSemilocalWhittakerFactorizationStatement.{u}

theorem kpThetaSemilocalWhittakerFromComponents : KPThetaSemilocalWhittakerFromComponents.{u} := by
  intro hfin hrank K _ _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ ε hε
  exact kpThetaSemilocalWhittakerFactorizationProperties_of_components_rankOne hζ c hc ρ hJ s hs
    hOpen hπ _ _ ε hε hcoeff
    (hfin K n hζ (r + 1) c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε)
    (hrank K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε)

end Langlands.KazhdanPatterson

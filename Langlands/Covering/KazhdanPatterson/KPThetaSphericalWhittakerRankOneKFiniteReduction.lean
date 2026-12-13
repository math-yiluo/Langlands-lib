import Langlands.Covering.KazhdanPatterson.KPThetaSphericalWhittakerRankOneKFiniteStatement
import Langlands.Covering.KazhdanPatterson.KPThetaWhittakerInfiniteFactorStatement
import Langlands.Covering.KazhdanPatterson.KPThetaSemilocalWhittakerRankOneReduction
import Langlands.Covering.KazhdanPatterson.KPTranslatedWhittakerLimit
import Langlands.Covering.KazhdanPatterson.KPComplexSplittingFactors

/-! # Comparing spherical Whittaker coefficients on the finite cover -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter _root_.MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Automorphic NumberField Langlands.Analysis.Meromorphic
open IsDedekindDomain KTheory HarmonicAnalysis GlobalClassFieldTheory.Reciprocity
open Langlands.Global.HeckeFunctionalEquation
open NormalizedTwoCocycle.Extension (projection)
open scoped Manifold TensorProduct

universe u

section Comparison

open TensorIsotypy
open scoped Classical

/-- Restrict a linear family of coefficients to the right coset `H e`,
parametrized by `H` via right multiplication by `e`. -/
def coefficientOnRightCoset {E Y : Type*} [Group E] [AddCommGroup Y] [Module ℂ Y]
    (H : Subgroup E) (e : E) (A : Y →ₗ[ℂ] (E → ℂ)) : Y →ₗ[ℂ] (H → ℂ) where
  toFun y x := A y (x.val * e)
  map_add' := by intros; simp only [map_add]; rfl
  map_smul' := by intros; simp only [map_smul]; rfl

theorem coefficientOnRightCoset_one {E Y : Type*} [Group E] [AddCommGroup Y] [Module ℂ Y]
    (H : Subgroup E) (A : Y →ₗ[ℂ] (E → ℂ)) (y : Y) (x : H) :
    coefficientOnRightCoset H 1 A y x = A y x.val :=
  congrArg (A y) (mul_one x.val)

/-- Compare two systems of coefficients of a tensor of irreducibles. Matching
on the entire subgroup for each vector separately suffices for proportionality
with a scalar independent of the vector. -/
theorem exists_eq_mul_of_match_on_subgroup
    {ι : Type*} [Fintype ι] {G : ι → Type*} [∀ i, Group (G i)]
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (ρ : ∀ i, Representation ℂ (G i) (V i)) [∀ i, (ρ i).IsIrreducible]
    (hS : ∀ i, ∀ φ : (ρ i).IntertwiningMap (ρ i),
      ∃ c : ℂ, φ = c • Representation.IntertwiningMap.id (ρ i))
    {E : Type*} [Group E] (H : Subgroup E) (j : ∀ i, G i →* E)
    (hj : ∀ i g, j i g ∈ H) (hcomm : ∀ i k, i ≠ k → ∀ g h, j i g * j k h = j k h * j i g)
    (A B : (⨂[ℂ] i, V i) →ₗ[ℂ] (E → ℂ))
    (hA : ∀ i g y x, A (slotRep ρ i g y) x = A y (x * j i g))
    (hB : ∀ i g y x, B (slotRep ρ i g y) x = B y (x * j i g))
    (e : E) (he : ∀ i g, e * j i g = j i g * e)
    (hm : ∀ y, ∃ z, ∀ x ∈ H, A y (x * e) = B z x) :
    ∃ c : ℂ, ∀ y, A y e = c * B y 1 := by
  let j' := fun i => (j i).codRestrict H (hj i)
  let π := fun i => (Whittaker.rightTranslation ℂ H).comp (j' i)
  have hπ : RestrictedTensor.CyclicEvaluation.Commuting π := by
    intro i k hik g h f
    funext x
    change f (x * j' i g * j' k h) = f (x * j' k h * j' i g)
    have heq : j' i g * j' k h = j' k h * j' i g := Subtype.ext (hcomm i k hik g h)
    rw [mul_assoc, mul_assoc, heq]
  let F := coefficientOnRightCoset H e A
  let F₀ := coefficientOnRightCoset H 1 B
  let M := jointIntertwiners ρ π ⊤
  have hF : F ∈ M := by
    refine ⟨fun _ => Submodule.mem_top, ?_⟩
    intro i g y
    funext x
    change A (slotRep ρ i g y) (x.val * e) = A y (x.val * j i g * e)
    rw [hA, mul_assoc, mul_assoc, he]
  have hF₀ : F₀ ∈ M := by
    refine ⟨fun _ => Submodule.mem_top, ?_⟩
    intro i g y
    funext x
    change F₀ (slotRep ρ i g y) x = F₀ y (x * j' i g)
    simp only [F₀, coefficientOnRightCoset_one]
    exact hB i g y x.val
  by_cases hn : ∃ y : ⨂[ℂ] i, V i, y ≠ 0
  · obtain ⟨y, hy⟩ := hn
    obtain ⟨z, hz⟩ := hm y
    have ht : y ⊗ₜ[ℂ] (⟨F, hF⟩ : M) = z ⊗ₜ[ℂ] (⟨F₀, hF₀⟩ : M) := by
      apply jointEval_injective (W := ⊤) hπ hS
      rw [jointEval_tmul, jointEval_tmul]
      exact funext fun x => (hz x x.property).trans (coefficientOnRightCoset_one H B z x).symm
    obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_eq_one ℂ hy
    have heq := congrArg ((TensorProduct.lid ℂ M).toLinearMap.comp (ℓ.rTensor M)) ht
    simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_coe,
      TensorProduct.lid_tmul, hℓ, one_smul] at heq
    have hf : F = ℓ z • F₀ := congrArg Subtype.val heq
    refine ⟨ℓ z, fun w => ?_⟩
    have hh := congrFun (LinearMap.congr_fun hf w) (1 : H)
    change A w (1 * e) = ℓ z * F₀ w 1 at hh
    simpa only [one_mul, F₀, coefficientOnRightCoset_one, Subgroup.coe_one] using hh
  · push Not at hn
    exact ⟨0, fun y => by rw [hn y, map_zero, zero_mul]; rfl⟩

end Comparison

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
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

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 4096 in
/-- The two assertions about fixing the infinite factor imply spherical rank one
under the uniform bounds for exceptional residues. -/
theorem kpThetaSphericalWhittakerRankOneKFiniteProperties_of_infiniteFactor
    [CompactSpace (AdeleQuotient K)] (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε)
    (hcoeff : ∀ (w : KTheory.NumberFieldPlace K) (α : TypeARoot (r + 1 + 1))
      (a b : (placeCompletion K w)ˣ),
      ρ w (typeASteinbergDefect α a b) = (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ w a b)⁻¹)
    (huni : HasKPExceptionalUniformBounds D₀ c hOpen hπ hA σ hσ ε)
    (hfac : KPThetaWhittakerInfiniteFactorProperties hζ c hc ρ hJ s hs ε hε hOpen hπ σ hσ)
    (himg : KPThetaFixedInfiniteFactorImageProperties hζ c hc ρ hJ s hs ε hε hOpen hπ σ hσ) :
    KPThetaSphericalWhittakerRankOneKFiniteProperties hζ c hc ρ hJ s hs ε hε hOpen hπ σ hσ := by
  classical
  intro ω l hω hl hexc χ hχ Λ hΛ Eis U hEis hmero θ hθ hb S hS R ψ hψc hψK hψnt
  obtain ⟨a, ha⟩ := hfac ω l hω hl hexc χ hχ Λ hΛ Eis U hEis hmero θ hθ hb S hS ψ hψc hψK hψnt
  obtain ⟨T₀, hT₀, hπ₀, him⟩ := himg ω l hω hl hexc χ hχ Λ hΛ Eis U hEis hmero θ hθ hb S hS R a
  obtain ⟨Ψ, rfl⟩ : ∃ Ψ : UnitaryAdditiveCharacter (Adeles K), Ψ.toAddChar = ψ :=
    ⟨{ toAddChar := ψ
       continuous_toFun := hψc
       nontrivial := fun h => by
         obtain ⟨x, hx⟩ := hψnt
         exact hx (by rw [h]; rfl) }, rfl⟩
  have hdiag : ∀ k : K, Ψ (diagonal K k) = 1 := hψK
  let V := Submodule.span ℂ (θ '' (kpArchimedeanFiniteEisensteinSections D₀ σ c hOpen hπ
    hA hσ ω : Set _))
  have hset : {f ∈ kpEisensteinSections D₀ c σ hOpen hπ hA hσ ω |
      Covering.CentralCover.IsInfiniteSubgroupFinite (kpCoverProjection D₀)
        (kpArchimedeanCompact K (r + 1)) f} =
      (kpArchimedeanFiniteEisensteinSections D₀ σ c hOpen hπ hA hσ ω : Set _) := by
    ext f
    exact (mem_kpArchimedeanFiniteEisensteinSections D₀ σ c hOpen hπ hA hσ).symm
  have hr := translatedWhittakerLimit D₀ c hOpen hπ hA σ hσ ε huni ω l hω hl χ hχ Λ hΛ
  dsimp only at hr
  rw [hset] at hr
  have hlim := hr Eis U hEis hmero Ψ.toAddChar hψc hψK
  let := (D₀).adelicTopology
  have hVC : V ≤ continuousRationalInvariantFunctions σ := by
    rw [Submodule.span_le]
    rintro _ ⟨f, hf, rfl⟩
    exact (hlim f hf hexc θ hθ 1).2.1
  let W (T : KPRealizationTensorSpace R →ₗ[ℂ] ((D₀).cocycle.Extension → ℂ)) (hT : ∀ y, T y ∈ V) :
      KPRealizationTensorSpace R →ₗ[ℂ] ((D₀).cocycle.Extension → ℂ) :=
    { toFun := fun y => borelWhittakerCoefficient 𝒰 Ψ.toAddChar (T y)
      map_add' := by
        intro y z
        rw [map_add]
        exact funext fun x => kpBorelWhittakerCoefficient_add hζ c hc ρ hJ s hs hOpen hπ σ hσ
          Ψ hdiag (hVC (hT y)) (hVC (hT z)) x
      map_smul' := by
        intro t y
        rw [map_smul]
        exact funext fun x => kpBorelWhittakerCoefficient_smul hζ c hc ρ hJ s hs hOpen hπ σ hσ
          Ψ hdiag (hVC (hT y)) t x }
  let j := fun v : S => WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v.1 c hc ρ hJ s hs
  have hW : ∀ (T : KPRealizationTensorSpace R →ₗ[ℂ] ((D₀).cocycle.Extension → ℂ))
      (hT : ∀ y, T y ∈ V),
      (∀ v g y, T (kpRealizationTensorRep R v g y) =
        Whittaker.rightTranslation ℂ (D₀).cocycle.Extension (j v g) (T y)) →
      ∀ v g y x, W T hT (TensorIsotypy.slotRep (fun w : S => (R w).rep) v g y) x =
        W T hT y (x * j v g) := by
    intro T hT htr v g y x
    rw [← kpRealizationTensorRep_eq_slotRep R]
    change borelWhittakerCoefficient 𝒰 Ψ.toAddChar (T (kpRealizationTensorRep R v g y)) x = _
    exact (congrArg (fun φ => borelWhittakerCoefficient 𝒰 Ψ.toAddChar φ x) (htr v g y)).trans
      (borelWhittakerCoefficient_mul_right 𝒰 Ψ.toAddChar (T y) (j v g) x)
  have : ∀ v : S, (R v).rep.IsIrreducible := fun v =>
    KPFinitePlaceRealization.isIrreducible_rep hζ c hc ρ hJ s hs hcoeff hexc (R v)
  have hSch := fun v : S =>
    KPFinitePlaceRealization.exists_eq_smul_id hζ c hc ρ hJ s hs hcoeff hexc (R v)
  have hj : ∀ v g, j v g ∈ kpFiniteAdelicCover D₀ := by
    intro v g
    apply mem_kpFiniteAdelicCover_of_eval
    intro w
    exact kpAdelicGLEval_projection_localEmbedding_of_ne D₀ (v := .inl v.val) (by simp)
      ((WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v.val c hc ρ hJ s hs).symm g)
  have hcj : ∀ v w, v ≠ w → ∀ g h, j v g * j w h = j w h * j v g :=
    fun _ _ h g k => kpFinitePlaceAdelicEmbedding_commute (fun e => h (Subtype.ext e)) g k
  refine ⟨(LinearMap.proj 1).comp (W T₀ hT₀), ?_⟩
  intro T hT htr hlevel e he hk
  refine exists_eq_mul_of_match_on_subgroup (fun v : S => (R v).rep) hSch
    (kpFiniteAdelicCover D₀) j hj hcj (W T hT) (W T₀ hT₀) (hW T hT htr) (hW T₀ hT₀ hπ₀) e ?_ ?_
  · intro v g
    exact RestrictedProductCocycleData.mul_localEmbedding_comm_of_placeCoordinate_eq_one D₀
      (he v v.property) ((WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v.val c hc ρ hJ s hs).symm g)
  · intro y
    obtain ⟨f, hf, hfa, hfk, hfw⟩ := ha (T y) (hT y) (hlevel y) e he hk
    obtain ⟨z, hz⟩ := him f hf hfa hfk
    refine ⟨z, fun x hx => ?_⟩
    exact (hfw x hx).trans
      (congrArg (fun φ => borelWhittakerCoefficient 𝒰 Ψ.toAddChar φ x) hz.symm)

end Langlands.KazhdanPatterson

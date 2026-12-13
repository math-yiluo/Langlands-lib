import Langlands.Covering.KazhdanPatterson.KPWhittakerRankOneLevelStable
import Langlands.Covering.KazhdanPatterson.KPThetaSphericalWhittakerRankOneKFiniteStatement
import Langlands.Covering.KazhdanPatterson.KPThetaFiniteComponentKFiniteStatement
import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueKFiniteStatement
import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueKFiniteEquivariance

/-!
# The rank-one property on compact-finite sections from its spherical case
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter _root_.MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.Covering.CentralCover
open Langlands.GeneralLinear Langlands.Automorphic NumberField Langlands.Analysis.Meromorphic
open IsDedekindDomain KTheory HarmonicAnalysis GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)
open scoped Manifold TensorProduct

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

/-- An element of the lifted level away from any set of places has trivial archimedean
projection, since the tame levels at the archimedean places are trivial. -/
theorem infinite_kpNumberFieldAdelicProjection_of_mem_liftedLevelAway
    {X : Set (KTheory.NumberFieldPlace K)} {k : (D₀).cocycle.Extension}
    (hk : k ∈ (D₀).liftedLevelAway X) :
    AdelicGL.infinite K (r + 1) (kpNumberFieldAdelicProjection D₀ k) = 1 := by
  obtain ⟨x, hx, -, rfl⟩ := (D₀).mem_liftedLevelAway_iff.mp hk
  exact RestrictedProductCocycleData.infinite_kpNumberFieldAdelicProjection_coverMap (D := D₀) hx

variable [∀ v, TopologicalSpace ((D₀).localCocycle v).Extension]
  [∀ v, IsTopologicalGroup ((D₀).localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen ((D₀).liftedLevel v : Set ((D₀).localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection ((D₀).localCocycle v)))
  (σ : RationalGL K (r + 1) →* (D₀).cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D₀ (σ γ) = AdelicGL.rational K (r + 1) γ)

set_option hygiene false in
local notation "hA" => (fun a : rootsOfUnity n K =>
  Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property))

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
/-- **The rank-one property on compact-finite sections from its inputs**: for the number field
cover built from the Hilbert symbol (`hcoeff`), the compact-finite properties of the finite
components (`KPThetaFiniteComponentKFiniteProperties`), of the exceptional residue
(`KPExceptionalResidueKFiniteProperties`) and the compact-finite rank-one property for vectors
spherical away from `S` (`KPThetaSphericalWhittakerRankOneKFiniteProperties`) give
`KPThetaSemilocalWhittakerRankOneKFiniteProperties`. -/
theorem kpThetaSemilocalWhittakerRankOneKFiniteProperties_of_inputs
    (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε) [CompactSpace (AdeleQuotient K)]
    (hcoeff : ∀ (w : KTheory.NumberFieldPlace K) (α : TypeARoot (r + 1 + 1))
      (a b : (placeCompletion K w)ˣ),
      ρ w (typeASteinbergDefect α a b) = (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ w a b)⁻¹)
    (hfin : KPThetaFiniteComponentKFiniteProperties hζ c hc ρ hJ s hs hOpen hπ σ hσ ε hε)
    (hres : KPExceptionalResidueKFiniteProperties D₀ c hOpen hπ hA σ hσ ε)
    (hsph : KPThetaSphericalWhittakerRankOneKFiniteProperties hζ c hc ρ hJ s hs ε hε hOpen hπ σ
      hσ) :
    KPThetaSemilocalWhittakerRankOneKFiniteProperties hζ c hc ρ hJ s hs ε hε hOpen hπ σ hσ := by
  classical
  intro ω l hω hl hexc χ hχ Λ hΛ Eis U hEis hmero θ hθ hb S hS R ψ hψc hψK hψnt
  obtain ⟨Ψ, rfl⟩ : ∃ Ψ : UnitaryAdditiveCharacter (Adeles K), Ψ.toAddChar = ψ :=
    ⟨{ toAddChar := ψ
       continuous_toFun := hψc
       nontrivial := fun h => by
         obtain ⟨x, hx⟩ := hψnt
         exact hx (by rw [h]; rfl) }, rfl⟩
  have hdiag : ∀ k : K, Ψ (diagonal K k) = 1 := hψK
  have hmem : ∀ f : (D₀).cocycle.Extension → ℂ,
      f ∈ kpArchimedeanFiniteEisensteinSections D₀ σ c hOpen hπ hA hσ ω ↔
        f ∈ kpEisensteinSections D₀ c σ hOpen hπ hA hσ ω ∧
          IsInfiniteSubgroupFinite (kpCoverProjection D₀) (kpArchimedeanCompact K (r + 1)) f :=
    fun f => mem_kpArchimedeanFiniteEisensteinSections D₀ σ c hOpen hπ hA hσ
  let W : Submodule ℂ ((D₀).cocycle.Extension → ℂ) :=
    Submodule.span ℂ (θ '' (kpArchimedeanFiniteEisensteinSections D₀ σ c hOpen hπ hA hσ ω :
      Set ((D₀).cocycle.Extension → ℂ)))
  have hres' := (hres ω l hω hl hexc χ hχ Λ hΛ Eis U
    (fun ν hν f hf F hF => hEis ν hν f ((hmem f).mpr hf) F hF)
    (fun f hf g => hmero f ((hmem f).mpr hf) g)).2 θ
    (fun f hf g => hθ f ((hmem f).mpr hf) g)
  have hWC : (letI := (D₀).adelicTopology; W ≤ continuousRationalInvariantFunctions σ) := by
    let := (D₀).adelicTopology
    rw [Submodule.span_le]
    rintro _ ⟨f, hf, rfl⟩
    have H := (hres' f ((hmem f).mp hf)).1
    exact ⟨H.1, H.2.2.1⟩
  have hWtr : ∀ h ∈ (D₀).liftedLevelAway (∅ : Set (KTheory.NumberFieldPlace K)), ∀ f ∈ W,
      Whittaker.rightTranslation ℂ (D₀).cocycle.Extension h f ∈ W := by
    intro h hh f hf
    have hinf := infinite_kpNumberFieldAdelicProjection_of_mem_liftedLevelAway hζ c hc ρ hJ s hs hh
    have hle : W ≤ W.comap (Whittaker.rightTranslation ℂ (D₀).cocycle.Extension h) := by
      rw [Submodule.span_le]
      rintro _ ⟨g, hg, rfl⟩
      show Whittaker.rightTranslation ℂ (D₀).cocycle.Extension h (θ g) ∈ W
      have hRg := rightTranslation_mem_kpArchimedeanFiniteEisensteinSections D₀ c hOpen hπ hA σ hσ
        ω hg hinf
      rw [← (hres' g ((hmem g).mp hg)).2 h ((hmem _).mp hRg)]
      exact Submodule.subset_span ⟨_, hRg, rfl⟩
    exact hle hf
  have hlevel : ∀ f ∈ W, ∃ X : Finset (KTheory.NumberFieldPlace K),
      ∀ k ∈ (D₀).liftedLevelAway (X : Set (KTheory.NumberFieldPlace K)), ∀ x, f (x * k) = f x := by
    intro f hf
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨g, hg, rfl⟩
      exact (D₀).exists_finset_forall_mem_liftedLevelAway_mul_eq_of_hasFiniteLevel
        (hres' g ((hmem g).mp hg)).1.2.2.2.1
    · exact ⟨∅, fun k _ x => rfl⟩
    · rintro f₁ f₂ - - ⟨X₁, h₁⟩ ⟨X₂, h₂⟩
      refine ⟨X₁ ∪ X₂, fun k hk x => ?_⟩
      have hk₁ := liftedLevelAway_anti hζ c hc ρ hJ s hs
        (Finset.coe_subset.mpr (Finset.subset_union_left (s₂ := X₂))) hk
      have hk₂ := liftedLevelAway_anti hζ c hc ρ hJ s hs
        (Finset.coe_subset.mpr (Finset.subset_union_right (s₁ := X₁))) hk
      show f₁ (x * k) + f₂ (x * k) = f₁ x + f₂ x
      rw [h₁ k hk₁ x, h₂ k hk₂ x]
    · rintro a f₁ - ⟨X₁, h₁⟩
      refine ⟨X₁, fun k hk x => ?_⟩
      show a * f₁ (x * k) = a * f₁ x
      rw [h₁ k hk x]
  have hirr : ∀ (v : HeightOneSpectrum (𝓞 K))
      (R' : KPFinitePlaceRealization hζ c hc ρ hJ s hs ε hε ω v), R'.rep.IsIrreducible :=
    fun v R' => R'.isIrreducible_rep hζ c hc ρ hJ s hs hcoeff hexc
  have hSchur : ∀ (v : HeightOneSpectrum (𝓞 K))
      (R' : KPFinitePlaceRealization hζ c hc ρ hJ s hs ε hε ω v)
      (φ : R'.rep.IntertwiningMap R'.rep),
      ∃ a : ℂ, φ = a • Representation.IntertwiningMap.id R'.rep :=
    fun v R' => R'.exists_eq_smul_id hζ c hc ρ hJ s hs hcoeff hexc
  have hiso : ∀ (S' : Finset (HeightOneSpectrum (𝓞 K)))
      (R' : ∀ v : S', KPFinitePlaceRealization hζ c hc ρ hJ s hs ε hε ω v) (v : S'),
      W ≤ ⨆ T ∈ TensorIsotypy.factorIntertwiners (fun w : S' => (R' w).rep)
        (fun w : S' => kpFinitePlaceRightTranslation (hζ := hζ) (c := c) (hJ := hJ) (hs := hs) w.1)
        W v, LinearMap.range T := by
    intro S' R' v
    have hlocal := hfin ω l hω hl hexc χ hχ Λ hΛ Eis U hEis hmero θ hθ v.1 (R' v).Dv
      (R' v).isHomeomorph (R' v).P (R' v).centralCharacter_eq (R' v).g (R' v).hg (R' v).μ
      (R' v).isHaarMeasure
    have htype := hlocal (by with_reducible_and_instances exact (R' v).I)
      (by with_reducible_and_instances exact (R' v).hasIntegral)
    with_reducible_and_instances
      exact KPFinitePlaceRealization.le_iSup_factorIntertwiners hζ c hc ρ hJ s hs R' v W htype
  have hb1 : ∀ v : HeightOneSpectrum (𝓞 K), HeightOneSpectrum.adicAbv K v (n : K) = 1 →
      ∀ R' : KPFinitePlaceRealization hζ c hc ρ hJ s hs ε hε ω v,
        Module.rank ℂ (kpWhittakerFunctionals
          (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ) R'.Dv
          (kpFinitePlace_natCast_ne_zero v) (kpFiniteLocalAdditiveCharacter Ψ hdiag v)
          R'.rep) = 1 := by
    intro v hv R'
    have h := hb v hv R'.Dv R'.isHomeomorph R'.P R'.centralCharacter_eq R'.g R'.hg R'.μ
      R'.isHaarMeasure (by with_reducible_and_instances exact R'.I)
      (by with_reducible_and_instances exact R'.hasIntegral)
      (kpFiniteLocalAdditiveCharacter Ψ hdiag v)
    unfold KPFinitePlaceRealization.rep
    with_reducible_and_instances exact h
  have Rall : ∀ v : HeightOneSpectrum (𝓞 K),
      KPFinitePlaceRealization hζ c hc ρ hJ s hs ε hε ω v := fun v =>
    Classical.choice (nonempty_kpFinitePlaceRealization_of_irreducible
      (h := kpFinitePlaceIrreducibleRealization_of_exceptional hζ c hc ρ hJ s hs ε hε hOpen hcoeff
        ω hω.1 hω.2.1 hexc v (hπ (.inl v))))
  have h0 := kpWhittakerRankOneAway_empty_of_spherical hζ c hc ρ hJ s hs hOpen hπ σ hσ ε hε ω W
    Ψ.toAddChar (fun S' hS' R' => hsph ω l hω hl hexc χ hχ Λ hΛ Eis U hEis hmero θ hθ hb S' hS' R'
      Ψ.toAddChar hψc hψK hψnt)
  have hAway := kpWhittakerRankOneAway_finset_of_levelStable hζ c hc ρ hJ s hs hOpen hπ σ hσ ε hε ω W
    Ψ hdiag hWtr hWC hirr hSchur hiso hb1 Rall h0
  have hRA : ∀ A : Finset (HeightOneSpectrum (𝓞 K)),
      KPWhittakerRankOneAt hζ c hc ρ hJ s hs hOpen hπ σ hσ ε hε ω W Ψ.toAddChar S Subtype.val R
        (A : Set (HeightOneSpectrum (𝓞 K))) := fun A => hAway A S hS R
  have hfinal := exists_dual_forall_borelWhittakerCoefficient_eq_mul_of_levelStable hζ c hc ρ hJ s hs
    hOpen hπ σ hσ W Ψ.toAddChar hWtr hlevel R (fun v => hirr v.1 (R v))
    (fun v => hSchur v.1 (R v)) hRA
  exact exists_dual_kpRealizationTensorSpace_of_tensor hζ c hc ρ hJ s hs hOpen hπ σ hσ W
    Ψ.toAddChar R hfinal

/-- **The rank-one property on compact-finite sections from its inputs**: the statements
`KPThetaFiniteComponentKFiniteStatement`, `KPExceptionalResidueKFiniteStatement` and
`KPThetaSphericalWhittakerRankOneKFiniteStatement` imply
`KPThetaSemilocalWhittakerRankOneKFiniteStatement`. -/
theorem kpThetaSemilocalWhittakerRankOneKFinite_of_inputs
    (hfin : KPThetaFiniteComponentKFiniteStatement.{u})
    (hres : KPExceptionalResidueKFiniteStatement.{u})
    (hsph : KPThetaSphericalWhittakerRankOneKFiniteStatement.{u}) :
    KPThetaSemilocalWhittakerRankOneKFiniteStatement.{u} := by
  intro K _ _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ ε hε
  exact kpThetaSemilocalWhittakerRankOneKFiniteProperties_of_inputs hζ c hc ρ hJ s hs hOpen hπ _ _
    ε hε hcoeff (hfin K n hζ (r + 1) c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε)
    (hres K n hζ (r + 1) c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε)
    (hsph K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε)

end Cover

end Langlands.KazhdanPatterson

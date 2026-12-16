import Langlands.Covering.KazhdanPatterson.KPLeviSphericalInduction
import Langlands.Covering.KazhdanPatterson.KPLeviTameTensor

/-! # Tame parameters of normalized inductions from discrete blocks -/
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option quotPrecheck false

namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory Langlands.Global NumberField IsDedekindDomain Langlands.Automorphic
open KTheory GlobalClassFieldTheory.Reciprocity Langlands.Correspondence Langlands.Unramified
open GeneralLinear.Iwasawa (IsUniformizingElement)
open NormalizedTwoCocycle.Extension (inl)
open CompletionPadic PadicField.TopologicalData Filter
open private tameDiagonal from Langlands.Covering.KazhdanPatterson.KPTameSeriesPair

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
variable {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ}
  (v : Global.FinitePlace K)
  (hv : (Sum.inl v : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n)
local notation "Fv" => (HeightOneSpectrum.adicAbv K v).Completion
variable (C : KPTraceCoverData hζ (r+1) c)
local notation "σ" => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "G" => (kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ).Extension
local notation "D" => C.tameSplit v hv
local notation "Hv" => WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v
local notation "εv" => kpFinitePlaceCoefficientCharacter hζ v C.ε.val C.ε.property

namespace KPTraceCoverData

section Block

variable {v hv C}

/-- View the given line's smooth model with a common coefficient character. -/
def TameLeviLine.asGenuine (A : C.TameLeviLine v hv)
    {ε : FaithfulCoefficientCharacter (rootsOfUnity n K)} (he : C.ε = ε) :
    letI := (D).topology
    GenuineSmoothRep.{0,0,0} (inl σ) (kpFinitePlaceCoefficientCharacter hζ v ε.val ε.property) := by
  let := (D).topology
  refine ⟨SmoothRep.of A.τ A.ha.1,?_⟩
  intro a y
  have h := A.hχ ⟨inl σ a,(σ).inl_mem_center a⟩ y
  rw [A.hε, he] at h
  exact h

theorem TameLeviLine.splitModel (A : C.TameLeviLine v hv)
    {ε : FaithfulCoefficientCharacter (rootsOfUnity n K)} (he : C.ε = ε)
    {ϖ : Fvˣ} (hϖ : IsUniformizingElement (ValuativeRel.valuation Fv) ϖ) :
    (A.model hϖ).IsKPSplitModel D (kpFinitePlace_natCast_ne_zero (n := n) v)
      (kpFinitePlaceCoefficientCharacter hζ v ε.val ε.property) ϖ := by
  subst ε
  exact kpCoverSphericalModel_isKPSplitModel (C.tameSplit_normalized v hv)
    (primitiveRoots_finitePlaceCompletion_nonempty hζ v)
    (kpFinitePlace_residueNormalizedAbsoluteValue_natCast v hv) (kpFinitePlace_rootsOfUnity_pow v)
    Hv c (Or.inr rfl) (tameDiagonal C v) hϖ A.χ A.hε A.hu

end Block

variable {k : ℕ} {l : Fin k → ℕ} (B : ∀ i, KPDiscreteLeviBlock hζ c (l i))
  (hs : ∑ i, (l i + 1) = r+1) (hk : 1 < k) (he : ∀ i, (B i).cover.ε = C.ε)
local notation "L" => kpLeviShape l hs
local notation "κ" => (fun i : Fin k => WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v 0
  (B i).cover.hc (B i).cover.ρ)
local notation "d" => (fun i : Fin k => (B i).cover.tameSplit v hv)
local notation "hn" => kpFinitePlace_natCast_ne_zero (n := n) v
local notation "hA" => kpFinitePlace_rootsOfUnity_pow (n := n) v

/-- The parameter belongs to a spherical line surviving in normalized
induction from a metaplectic tensor product of the specified block models. -/
def HasInducedLeviLine (ϖ : Fvˣ)
    (A : ∀ i, (B i).cover.TameLeviLine v hv) (u : Eigenvalues (r+1)) : Prop :=
  letI : LocallyCompactSpace (GeneralLinear (r+1) Fv) := LocalFieldTopology.generalLinear_locallyCompactSpace Fv _
  letI : NonarchimedeanGroup (GeneralLinear (r+1) Fv) := LocalFieldTopology.generalLinear_nonarchimedean Fv _
  letI := (D).topology
  letI : LocallyCompactSpace G := (D).locallyCompactSpace
  letI : NonarchimedeanGroup G := (D).nonarchimedeanGroup
  letI : MeasurableSpace G := borel _
  ∃ (μ : Measure G) (_ : μ.IsHaarMeasure) (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
    (τ : Representation ℂ G V) (ha : IsAdmissible τ)
    (hd : Module.finrank ℂ (fixedVectors τ (D).lift.range) = 1)
    (x : fixedVectors τ (D).lift.range) (χ : Subgroup.center G →* ℂˣ)
    (_ : ∀ a, χ ⟨inl σ a, (σ).inl_mem_center a⟩ = (εv).val a)
    (m : NormalizedTwoCocycle.MapData (blockLeviCocycle L κ Hv c) σ (MonoidHom.id _)
      ((L).leviEmbedding Fv)) (ω : Subgroup.center G →* ℂˣ)
    (Y : GenuineSmoothRep.{0,0,0} (leviPreimageCoefficientInclusion L σ) εv)
    (j : τ.IntertwiningMap (((kpNormalizedInduction σ D hn εv L).obj Y).obj.representation)),
    j x.val ≠ 0 ∧ (∀ a : Subgroup.center G, ∀ y, τ a.val y = (χ a : ℂ) • y) ∧
    u = C.tameModelParameter v hv μ ϖ τ ha hd ∧
    IsGenuineMetaplecticTensorProduct L n σ hn D εv κ Hv c m hA d (lt_trans Nat.zero_lt_one hk)
      (fun i => (A i).asGenuine (he i)) ω Y

variable {v hv C B hs hk he}

theorem HasInducedLeviLine.tensor (h1 : KPMezoAssumptionOne n (r+1) c)
    {ϖ : Fvˣ} (hϖ : IsUniformizingElement (ValuativeRel.valuation Fv) ϖ)
    {A : ∀ i, (B i).cover.TameLeviLine v hv} {u : Eigenvalues (r+1)}
    (h : C.HasInducedLeviLine v hv B hs hk he ϖ A u) :
    C.HasLeviTensor v hv B (L).indexEquiv hϖ A u := by
  let : LocallyCompactSpace (GeneralLinear (r+1) Fv) := LocalFieldTopology.generalLinear_locallyCompactSpace Fv _
  let : NonarchimedeanGroup (GeneralLinear (r+1) Fv) := LocalFieldTopology.generalLinear_nonarchimedean Fv _
  let := (D).topology
  let : LocallyCompactSpace G := (D).locallyCompactSpace
  let : NonarchimedeanGroup G := (D).nonarchimedeanGroup
  let : MeasurableSpace G := borel _
  obtain ⟨μ,hμ,V,add,modV,τ,ha,hd,x,χ,hε,m,ω,Y,j,hj,hχ,hu,ht⟩ := h
  have hx : x.val ≠ 0 := fun hz => hj (by rw [hz,map_zero])
  have hur (a : Subgroup.center G) (ha : a.val ∈ (D).lift.range) : χ a = 1 := by
    have heq : (χ a : ℂ) • x.val = (1 : ℂ) • x.val := by
      rw [← hχ,one_smul]
      exact x.property ⟨_,ha⟩
    exact Units.ext (smul_left_injective ℂ hx heq)
  have hr : 1 < r+1 := by
    rw [← hs,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
    omega
  obtain ⟨P,gp,J,hc,hout,hm⟩ := ht.sphericalPresentation (N := fun i => (A i).model hϖ)
    (fun i => tameDiagonal (B i).cover v) (tameDiagonal C v)
    (primitiveRoots_finitePlaceCompletion_nonempty hζ v) (Or.inr rfl) (C.tameSplit_normalized v hv)
    (kpFinitePlace_residueNormalizedAbsoluteValue_natCast v hv) hϖ χ hε hur hr h1
    (fun i => (B i).cover.tameSplit_normalized v hv) (fun i => (A i).splitModel (he i) hϖ)
    τ x.val x.property hχ (fun i => (A i).hi) (fun i => ⟨_,(A i).hne,(A i).x.property⟩)
    (fun i => (A i).hχ) j hj
  exact ⟨μ,hμ,V,add,modV,τ,ha,hd,x,χ,hε,hur,P,gp,J,hχ,hu,hc,hout,hm⟩

end KPTraceCoverData

variable {V : Finset (Global.FinitePlace K)} {k : ℕ} {l : Fin k → ℕ}
  {B : ∀ i, KPDiscreteLeviBlock hζ c (l i)} {C} {u : {v // v ∉ V} → Eigenvalues (r+1)}

/-- Normalized induction from the same proper family of discrete blocks
at almost every place supplies a permitted Levi parameter. -/
theorem KPLeviParameter.of_inducedLeviLine [CompactSpace (AdeleQuotient K)]
    (h1 : KPMezoAssumptionOne n (r+1) c) (hk : 1 < k) (hs : ∑ i, (l i + 1) = r+1)
    (hε : ∀ i, (B i).cover.ε = C.ε)
    (e : ∀ w : Global.FinitePlace K, FiniteCompletion K w ≃+* (HeightOneSpectrum.adicAbv K w).Completion)
    (he : ∀ w, Continuous (e w) ∧ Continuous (e w).symm)
    (h : ∀ᶠ v : Global.FinitePlace K in cofinite, ∀ hvV : v ∉ V,
      ∀ (hv : (Sum.inl v : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n)
        {ϖ : (HeightOneSpectrum.adicAbv K v).Completionˣ}
        (_ : IsUniformizingElement (ValuativeRel.valuation (HeightOneSpectrum.adicAbv K v).Completion) ϖ)
        (A : ∀ i, (B i).cover.TameLeviLine v hv), (∀ i, (B i).IsLine v hv (A i)) →
          C.HasInducedLeviLine v hv B hs hk hε ϖ A (u ⟨v,hvV⟩)) :
    KPLeviParameter (V := V) (KPGenuineBlockSystem hζ c) u := by
  apply KPLeviParameter.of_discreteBlocks (C := C) (B := B) (d := (kpLeviShape l hs).indexEquiv)
    h1 hk e he
  apply KPTraceCoverData.eventually_leviEvaluation
  filter_upwards [h] with v hv hV ht ϖ hϖ A hA
  exact ((hv hV ht hϖ A hA).tensor h1 hϖ).evaluation

end Langlands.KazhdanPatterson

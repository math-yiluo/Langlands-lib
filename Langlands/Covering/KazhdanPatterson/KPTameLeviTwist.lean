import Langlands.Covering.KazhdanPatterson.KPCoverParameterTwist
import Langlands.Covering.KazhdanPatterson.KPLeviTameInduction
import Langlands.Representation.Twist.SubquotientProof

/-! # Unramified twists of the spherical lines of a covering Levi -/
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
set_option quotPrecheck false

namespace Langlands.KazhdanPatterson.KPTraceCoverData
open _root_.MeasureTheory Langlands.Global NumberField IsDedekindDomain Langlands.Automorphic
open KTheory GlobalClassFieldTheory.Reciprocity Langlands.Correspondence Langlands.Unramified
open GeneralLinear.Iwasawa (diagonalUnits IsUniformizingElement)
open NormalizedTwoCocycle.Extension (inl projection_inl)
open CompletionPadic PadicField.TopologicalData Filter
open private tameDiagonal from Langlands.Covering.KazhdanPatterson.KPTameSeriesPair

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ (r + 1) c)
  (v : HeightOneSpectrum (𝓞 K))
  (hv : (Sum.inl v : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n)

local notation "σ" => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "G" => (kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ).Extension
local notation "Fv" => (HeightOneSpectrum.adicAbv K v).Completion
local notation "D" => C.tameSplit v hv
local notation "U" => kpLiftOpenSubgroup σ (C.tameSplit v hv)
local notation "hU" => isCompact_kpLiftOpenSubgroup (C.tameSplit_normalized v hv)
local notation "E" => CompletionPadic.padicField v
local notation "Hv" => WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v

variable {C v hv} (A : C.TameLeviLine v hv)
  {ϖ : (HeightOneSpectrum.adicAbv K v).Completionˣ}
  (hϖ : IsUniformizingElement (ValuativeRel.valuation (HeightOneSpectrum.adicAbv K v).Completion) ϖ)
  (z : ℂˣ)

local notation "ψ" => kpCoverUnramifiedCharacter σ hϖ z

/-- The twisted block line, keeping the original spherical vector. -/
def TameLeviLine.twist : C.TameLeviLine v hv := by
  let := (D).topology
  have := (D).isTopologicalGroup
  have hk := kpCoverUnramifiedCharacter_level σ hϖ z (C.tameSplit v hv) (C.tameSplit_normalized v hv).1
  have he := fixedVectors_twist_eq_of_le_ker ψ A.τ _ hk
  refine ⟨A.space,Langlands.twist ψ A.τ,
    (isAdmissible_twist_iff ψ A.τ (Subgroup.isOpen_mono hk (U).isOpen)).mpr A.ha,
    (isIrreducible_twist_iff ψ A.τ).mpr A.hi,by rw [he,A.hd],
    ⟨A.x.val,by rw [he]; exact A.x.property⟩,A.hne,
    (ψ).comp (Subgroup.center G).subtype * A.χ,?_,?_,?_⟩
  · intro a y
    change (ψ a.val : ℂ) • A.τ a.val y = ((ψ a.val * A.χ a : ℂˣ) : ℂ) • y
    rw [A.hχ, smul_smul, Units.val_mul]
  · intro a
    change ψ (inl σ a) * A.χ _ = _
    rw [A.hε, kpCoverUnramifiedCharacter, kpDeterminantCharacter_apply, projection_inl,
      map_one, map_one, one_mul]
  · intro a ha
    change ψ a.val * A.χ a = _
    rw [MonoidHom.mem_ker.mp (hk ha), A.hu a ha, one_mul]

/-- The local parameter of a chosen block line with the standard Haar measure. -/
def TameLeviLine.parameter (ϖ : Fvˣ) : Eigenvalues (r+1) := by
  let := (D).topology
  have := (D).isTopologicalGroup
  have := (D).t2Space
  have := (D).locallyCompactSpace
  let : MeasurableSpace G := borel _
  have : BorelSpace G := ⟨rfl⟩
  exact C.tameModelParameter v hv Measure.haar ϖ A.τ A.ha A.hd

theorem TameLeviLine.parameter_twist :
    (A.twist hϖ z).parameter ϖ = Eigenvalues.scale (z ^ n) (A.parameter ϖ) := by
  let := (D).topology
  have := (D).isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space Fv (r+1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace Fv (r+1)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace Fv (r+1)
  have := (D).t2Space
  have := (D).locallyCompactSpace
  have := (D).totallyDisconnectedSpace
  let : MeasurableSpace G := borel _
  have : BorelSpace G := ⟨rfl⟩
  have hk := kpCoverUnramifiedCharacter_level σ hϖ z (C.tameSplit v hv) (C.tameSplit_normalized v hv).1
  exact kpCoverStandardParameter_twist σ hϖ z Measure.haar U hU hk A.τ A.ha A.hd E

/-- A normalized functional on a local line gives a block coefficient for
its local parameter, independently of any automorphic realization. -/
theorem TameLeviLine.localCoefficient
    (e : FiniteCompletion K v ≃+* Fv) (he : Continuous e ∧ Continuous e.symm)
    (hgen : HasKPStandardGenerators Fv r ϖ) (L : Module.Dual ℂ A.space) (hx : L A.x = 1) :
    (A.model hϖ).HasKPLeviBlockCoefficient (A.coefficient L) (A.parameter ϖ) := by
  let := (D).topology
  have := (D).isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space Fv (r+1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace Fv (r+1)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace Fv (r+1)
  have := (D).t2Space
  have := (D).locallyCompactSpace
  have := (D).totallyDisconnectedSpace
  have := localSplit_secondCountableTopology σ D
  let : MeasurableSpace G := borel _
  have : BorelSpace G := ⟨rfl⟩
  have he₁ : @Continuous _ _ (E).canonicalTopologicalData.topology
      (inferInstanceAs (TopologicalSpace Fv)) e := by
    rw [← completion_topology_eq v]
    exact he.1
  have he₂ : @Continuous _ _ (inferInstanceAs (TopologicalSpace Fv))
      (E).canonicalTopologicalData.topology e.symm := by
    rw [← completion_topology_eq v]
    exact he.2
  exact hasKPLeviBlockCoefficient_of_standardParameter hϖ (C.tameSplit_normalized v hv)
    (primitiveRoots_finitePlaceCompletion_nonempty hζ v)
    (kpFinitePlace_residueNormalizedAbsoluteValue_natCast v hv) (kpFinitePlace_rootsOfUnity_pow v)
    Hv c (Or.inr rfl) (tameDiagonal C v) E e he₁ he₂ A.χ A.hε A.hu
    (WeilHilbertSymbol.kpFinitePlace_residue_natCast_ne_zero v hv) hgen A.τ A.hχ A.x L hx Measure.haar A.ha A.hd

variable {k : ℕ} {m : Fin k → ℕ} {B : ∀ i, KPDiscreteLeviBlock hζ c (m i)}
  {d : (Σ i, Fin (m i+1)) ≃ Fin (r+1)}

/-- With local parameters the product formula also applies after twisting
at the place in question. -/
theorem HasLeviEvaluation.localEulerPolynomial (e : FiniteCompletion K v ≃+* Fv)
    (he : Continuous e ∧ Continuous e.symm)
    {ϖ : Fvˣ} {hϖ : IsUniformizingElement (ValuativeRel.valuation Fv) ϖ}
    (hgen : ∀ i, HasKPStandardGenerators Fv (m i) ϖ)
    {A : ∀ i, (B i).cover.TameLeviLine v hv}
    {u : Eigenvalues (r+1)} (h : C.HasLeviEvaluation v hv B d hϖ A u) :
    u.eulerPolynomial = ∏ i, ((A i).parameter ϖ).eulerPolynomial := by
  let := (D).topology
  have := (D).isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space Fv (r+1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace Fv (r+1)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace Fv (r+1)
  have := (D).t2Space
  have := (D).locallyCompactSpace
  have := (D).totallyDisconnectedSpace
  let : MeasurableSpace G := borel _
  have : BorelSpace G := ⟨rfl⟩
  obtain ⟨μ,_,V,_,_,τ,ha,hd,x,P,χ,hε,hu,L,hχ,hx,hL,rfl,hprod⟩ := h
  have he₁ : @Continuous _ _ (E).canonicalTopologicalData.topology
      (inferInstanceAs (TopologicalSpace Fv)) e := by
    rw [← completion_topology_eq v]
    exact he.1
  have he₂ : @Continuous _ _ (inferInstanceAs (TopologicalSpace Fv))
      (E).canonicalTopologicalData.topology e.symm := by
    rw [← completion_topology_eq v]
    exact he.2
  exact kpCoverStandardParameter_levi_eulerPolynomial hϖ (C.tameSplit_normalized v hv)
    (primitiveRoots_finitePlaceCompletion_nonempty hζ v)
    (kpFinitePlace_residueNormalizedAbsoluteValue_natCast v hv) (kpFinitePlace_rootsOfUnity_pow v)
    Hv c (Or.inr rfl) (tameDiagonal C v) E e he₁ he₂ χ hε hu τ hχ x P hx hprod
    (fun i => (A i).localCoefficient hϖ e he (hgen i) (L i) (hL i)) μ ha hd

/-- The roots of the standard parameter of the induced line come from
the block parameters with their respective power twists. -/
theorem HasInducedLeviLine.twisted_eulerPolynomial
    (h1 : KPMezoAssumptionOne n (r+1) c)
    (e : FiniteCompletion K v ≃+* Fv) (he : Continuous e ∧ Continuous e.symm)
    (hgen : ∀ i, HasKPStandardGenerators Fv (m i) ϖ)
    {hs : ∑ i, (m i + 1) = r+1} {hk : 1 < k} {hε : ∀ i, (B i).cover.ε = C.ε}
    (A : ∀ i, (B i).cover.TameLeviLine v hv) (w : Fin k → ℂˣ) {u : Eigenvalues (r+1)}
    (h : C.HasInducedLeviLine v hv B hs hk hε ϖ (fun i => (A i).twist hϖ (w i)) u) :
    u.eulerPolynomial = ∏ i, (Eigenvalues.scale (w i ^ n) ((A i).parameter ϖ)).eulerPolynomial := by
  rw [(h.tensor h1 hϖ).evaluation.localEulerPolynomial e he hgen]
  exact Finset.prod_congr rfl fun i _ => congrArg Eigenvalues.eulerPolynomial
    ((A i).parameter_twist hϖ (w i))

end Langlands.KazhdanPatterson.KPTraceCoverData

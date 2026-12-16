import Langlands.Covering.KazhdanPatterson.KPFixedCentreTameDegree
import Langlands.Covering.KazhdanPatterson.KPFixedCentreTameSeries
import Langlands.Covering.KazhdanPatterson.KPFixedCentreOccurrence
import Langlands.Covering.KazhdanPatterson.KPTameLiftParameter
import Langlands.Covering.KazhdanPatterson.KPTameTupleParameter
import Langlands.Covering.KazhdanPatterson.KPCuspidalPrincipalSeries
import Langlands.Covering.KazhdanPatterson.KPFinitePlaceInducingData

/-! # Spherical targets from compatible tame tuples -/
noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

namespace Langlands.KazhdanPatterson
open GeneralLinear GeneralLinear.Iwasawa Multiplicative ValuativeRel Conductor _root_.MeasureTheory
open NormalizedTwoCocycle.Extension (projection inl sectionMap)
open Correspondence Langlands.Unramified PadicField.TopologicalData

attribute [local instance] trivialCoefficientAction heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r : ℕ} {ϖ : Fˣ} (hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ)
variable {n : ℕ} [NeZero n] {κ : CentralTwoCocycle (GeneralLinear (r + 1) F) (rootsOfUnity n F)}
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
variable
  {D : LocalSplitData (projection (κ.pointwiseMul (determinantTwist (r := r+1) H c)))} {hn : (n : F) ≠ 0}
  (hD : IsKPNormalizedIntegralSplitData (κ.pointwiseMul (determinantTwist (r := r+1) H c)) D hn)
  (hζ : (primitiveRoots n F).Nonempty)
  (hn1 : LocalField.residueNormalizedAbsoluteValue F (n : F) = 1)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
  (hσt : ∀ a b : Fin (r + 1) → Fˣ, (κ.pointwiseMul (determinantTwist (r := r+1) H c)) (diagonalUnits a, diagonalUnits b) = torusPairing H c a b)
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)} {P : KPPrincipalSeriesCharacter (κ.pointwiseMul (determinantTwist (r := r+1) H c)) D ε}
  {p : ℕ} [Fact p.Prime] (E : PadicField.{0} p) (e : E.Carrier ≃+* F)
  (he : Continuous e) (he' : Continuous e.symm) {z : Fin (r+1) → ℂˣ}

local notation "σ" => κ.pointwiseMul (determinantTwist (r := r+1) H c)

include hϖ he he' hζ hn1 hH in
private theorem fixedTupleWitness
    (hκ : ∀ a b : Fin (r+1) → Fˣ, κ (diagonalUnits a, diagonalUnits b) = torusPairing H 0 a b)
    (ω : Subgroup.center (σ).Extension →* ℂˣ) (hi : (kpTupleLinearSeries E e z).IsIrreducible) :
    letI := D.topology
    Classification.HasScalarCharacter (P.principalSeries hn).obj.representation
      (Subgroup.center (σ).Extension).subtype ω →
    IsKPTameTupleSeries E e σ D H c hA hσt ε z P →
    (P.principalSeries hn).obj.IsIrreducible → (P.principalSeries hn).obj.IsAdmissible →
    Module.finrank ℂ (fixedVectors (P.principalSeries hn).obj.representation D.lift.range) = 1 →
    haveI := D.isTopologicalGroup
    haveI := LocalFieldTopology.generalLinear_t2Space F (r+1)
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F (r+1)
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (r+1)
    haveI := D.t2Space
    haveI := D.locallyCompactSpace
    haveI := D.totallyDisconnectedSpace
    let K := kpLiftOpenSubgroup (κ.pointwiseMul (determinantTwist (r := r+1) H c)) D
    let hK := isCompact_kpLiftOpenSubgroup hD
    letI : MeasurableSpace (σ).Extension := borel _
    haveI : BorelSpace (σ).Extension := ⟨rfl⟩
    ∀ (μ : Measure (σ).Extension) [μ.IsHaarMeasure],
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (τ : Representation ℂ (σ).Extension V)
      (ha : IsAdmissible τ) (hd : Module.finrank ℂ (fixedVectors τ D.lift.range) = 1),
      kpCoverStandardParameter σ μ K hK ϖ τ ha hd E = Eigenvalues.ofTuple z ∧
      IsKPCharacterLiftWithCentre hn κ H c D ε ω τ (kpTupleLinearSeries E e z) := by
  let := D.topology
  intro hc hp hir ha hd
  have := D.isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space F (r+1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F (r+1)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (r+1)
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  intro K hK
  let : MeasurableSpace (σ).Extension := borel _
  have : BorelSpace (σ).Extension := ⟨rfl⟩
  intro μ hμ
  exact ⟨_, _, _, (P.principalSeries hn).obj.representation, ha, hd,
    IsKPTameTupleSeries.standardParameter hϖ hD hζ hn1 hA H c hH hσt E e he he'
      hp μ ha hir hd, hc, hp.characterLift_degree hn hζ κ H c hH hκ he he' hn1 hi hir⟩

end Langlands.KazhdanPatterson


namespace Langlands.KazhdanPatterson.KPTraceCoverData
set_option maxHeartbeats 1800000

open _root_.MeasureTheory Langlands.Global NumberField IsDedekindDomain Langlands.Automorphic
open KTheory GlobalClassFieldTheory.Reciprocity Langlands.Correspondence Langlands.Unramified
open GeneralLinear.Iwasawa (diagonalUnits)
open CompletionPadic PadicField.TopologicalData

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ (r + 1) c)
  (v : HeightOneSpectrum (𝓞 K))
  (hv : (Sum.inl v : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n)
  (e : ∀ w : HeightOneSpectrum (𝓞 K),
    FiniteCompletion K w ≃+* (HeightOneSpectrum.adicAbv K w).Completion)

local notation "σ" => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "G" => (kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ).Extension
local notation "Fv" => (HeightOneSpectrum.adicAbv K v).Completion
local notation "Hv" => WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v
local notation "D" => C.tameSplit v hv
local notation "εv" => kpFinitePlaceCoefficientCharacter hζ v C.ε.val C.ε.property
local notation "E" => CompletionPadic.padicField v
local notation "hn" => kpFinitePlace_natCast_ne_zero (n := n) v

local notation "Ωv" => kpFixedCentreRestriction hζ c C.hc C.ρ C.hJ C.s C.hs v

private theorem seriesForTuple (he : Continuous (e v) ∧ Continuous (e v).symm)
    (hdiag : ∀ a b : Fin (r+1) → Fvˣ, σ (diagonalUnits a, diagonalUnits b) = torusPairing Hv c a b)
    (z : Fin (r+1) → ℂˣ) (hi : (kpCompletionPrincipalSeries v (e v) z).IsIrreducible)
    (ω : Subgroup.center G →* ℂˣ) (hω : IsKPTameTupleCentre E (e v) σ D
      (kpFinitePlace_rootsOfUnity_pow v) εv z ω) :
    letI := (D).topology
    ∃ P : KPPrincipalSeriesCharacter σ D εv,
      Classification.HasScalarCharacter (P.principalSeries hn).obj.representation
        (Subgroup.center G).subtype ω ∧
      IsKPTameTupleSeries E (e v) σ D Hv c (kpFinitePlace_rootsOfUnity_pow v) hdiag εv z P ∧
      (P.principalSeries hn).obj.IsIrreducible ∧ (P.principalSeries hn).obj.IsAdmissible ∧
      Module.finrank ℂ (fixedVectors (P.principalSeries hn).obj.representation (D).lift.range) = 1 := by
  let := (D).topology
  let a := Matrix.GeneralLinearGroup.map (n := Fin (r+1)) (e v).symm.toRingHom
  have hs : Function.Surjective a := by
    intro g
    refine ⟨Matrix.GeneralLinearGroup.map (e v).toRingHom g, ?_⟩
    ext j k
    simp [a]
  have hir := (Clifford.isIrreducible_comp_iff_of_surjective a hs
    (principalSeriesOfTuple E z)).mp hi
  have he₁ : @Continuous _ _ (E).canonicalTopologicalData.topology
      (inferInstanceAs (TopologicalSpace Fv)) (e v) := by
    rw [← completion_topology_eq v]
    exact he.1
  have he₂ : @Continuous _ _ (inferInstanceAs (TopologicalSpace Fv))
      (E).canonicalTopologicalData.topology (e v).symm := by
    rw [← completion_topology_eq v]
    exact he.2
  exact exists_kpTameTupleSeries_withCentre E (e v) he₁ he₂ σ D hn Hv c
    (kpFinitePlace_rootsOfUnity_pow v) hdiag εv
    (primitiveRoots_finitePlaceCompletion_nonempty hζ v) (Or.inr rfl)
    (C.hc (.inl v)) (kpFinitePlaceKernelCharacter hζ v C.ρ)
    (WeilHilbertSymbol.kpFinitePlaceKernelCharacter_defect hζ v C.ρ C.hcoeff)
    (steinbergKPCocycle_eq_twist_zero _ _ _ _ _ _).symm (C.tameSplit_normalized v hv)
    (WeilHilbertSymbol.kpFinitePlace_residue_natCast_ne_zero v hv) z hir ω hω

variable [CompactSpace (AdeleQuotient K)]

/-- Ordinary tuple realization and compatibility with the restriction of the adelic centre. -/
def HasCompatibleTameTuple (S : CuspidalOperatorRealization K r)
    (Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ) (u : Eigenvalues (r+1)) : Prop :=
  ∃ z : Fin (r+1) → ℂˣ, Eigenvalues.ofTuple z = u ∧
    (kpCompletionPrincipalSeries v (e v) z).IsIrreducible ∧
    IsCuspidalRealizationLocalComponent S v
      ((kpCompletionPrincipalSeries v (e v) z).comp (Matrix.GeneralLinearGroup.map (e v).toRingHom)) ∧
    IsKPTameTupleCentre E (e v) σ D (kpFinitePlace_rootsOfUnity_pow v) εv z (Ωv Ω)

/-- Realize the local fixed-centre target and its standard parameter simultaneously. -/
theorem HasCompatibleTameTuple.target (he : Continuous (e v) ∧ Continuous (e v).symm)
    {S : CuspidalOperatorRealization K r} {Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ}
    {u : Eigenvalues (r+1)} (h : C.HasCompatibleTameTuple v hv e S Ω u) :
    letI := (D).topology
    letI : MeasurableSpace G := borel _
    ∀ (μ : Measure G) [μ.IsHaarMeasure] (ϖ : Fvˣ),
      GeneralLinear.Iwasawa.IsUniformizingElement (ValuativeRel.valuation Fv) ϖ →
      ∃ (V W : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : AddCommGroup W) (_ : Module ℂ W)
        (τ : Representation ℂ G V) (π : Representation ℂ (GeneralLinear (r+1) Fv) W)
        (ha : IsAdmissible τ) (hd : Module.finrank ℂ (fixedVectors τ (D).lift.range) = 1),
        C.IsFixedCentreTarget v e S D Ω τ π ∧ C.tameModelParameter v hv μ ϖ τ ha hd = u := by
  let := (D).topology
  let : MeasurableSpace G := borel _
  intro μ hμ ϖ hϖ
  obtain ⟨z, rfl, hi, hl, hω⟩ := h
  have hdiag (a b : Fin (r+1) → Fvˣ) :
      σ (diagonalUnits a, diagonalUnits b) = torusPairing Hv c a b := by
    rw [kpFinitePlaceTwistedCocycle_apply]
    exact WeilHilbertSymbol.kpFinitePlaceLocalCocycle_diagonal hζ c C.hc C.ρ C.hcoeff v a b
  obtain ⟨P, hc, hp, hirr, had, hd⟩ := C.seriesForTuple v hv e he hdiag z hi (Ωv Ω) hω
  have he₁ : @Continuous _ _ (E).canonicalTopologicalData.topology
      (inferInstanceAs (TopologicalSpace Fv)) (e v) := by
    rw [← completion_topology_eq v]
    exact he.1
  have he₂ : @Continuous _ _ (inferInstanceAs (TopologicalSpace Fv))
      (E).canonicalTopologicalData.topology (e v).symm := by
    rw [← completion_topology_eq v]
    exact he.2
  obtain ⟨V, av, mv, τ, ha, hd', hu, ht⟩ := fixedTupleWitness (P := P) (z := z) («D» := D) (ε := εv) («hn» := hn)
    (κ := WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v 0 C.hc C.ρ)
    hϖ Hv c (C.tameSplit_normalized v hv) (primitiveRoots_finitePlaceCompletion_nonempty hζ v)
    (kpFinitePlace_residueNormalizedAbsoluteValue_natCast v hv) (kpFinitePlace_rootsOfUnity_pow v)
    (Or.inr rfl) hdiag E (e v) he₁ he₂
    (WeilHilbertSymbol.kpFinitePlaceLocalCocycle_diagonal hζ 0 C.hc C.ρ C.hcoeff v)
    (Ωv Ω) hi hc hp hirr had hd μ
  exact ⟨V, _, av, mv, _, _, τ, kpCompletionPrincipalSeries v (e v) z,
    ha, hd', ⟨hl, ht⟩, hu⟩

end Langlands.KazhdanPatterson.KPTraceCoverData

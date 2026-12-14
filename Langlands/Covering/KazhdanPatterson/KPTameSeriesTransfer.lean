import Langlands.Covering.KazhdanPatterson.KPTameSeriesPair
import Langlands.Covering.KazhdanPatterson.KPTameTupleParameter

/-! # Tame series and cuspidal lift parameters -/

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 750000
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

include hϖ he he' hζ hn1 hH in
private theorem tupleWitness {W : Type} [AddCommGroup W] [Module ℂ W]
    (π : Representation ℂ (GeneralLinear (r+1) F) W) :
    letI := D.topology
    IsKPTameTupleSeries E e (κ.pointwiseMul (determinantTwist (r := r+1) H c)) D H c hA hσt ε z P ∧
      (P.principalSeries hn).obj.IsIrreducible ∧ (P.principalSeries hn).obj.IsAdmissible ∧
      Module.finrank ℂ (fixedVectors (P.principalSeries hn).obj.representation D.lift.range) = 1 →
    IsKPCharacterLift hn κ H c D ε (P.principalSeries hn).obj.representation π →
    haveI := D.isTopologicalGroup
    haveI := LocalFieldTopology.generalLinear_t2Space F (r+1)
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F (r+1)
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (r+1)
    haveI := D.t2Space
    haveI := D.locallyCompactSpace
    haveI := D.totallyDisconnectedSpace
    let K := kpLiftOpenSubgroup (κ.pointwiseMul (determinantTwist (r := r+1) H c)) D
    let hK := isCompact_kpLiftOpenSubgroup hD
    letI : MeasurableSpace ((κ.pointwiseMul (determinantTwist (r := r+1) H c))).Extension := borel _
    haveI : BorelSpace ((κ.pointwiseMul (determinantTwist (r := r+1) H c))).Extension := ⟨rfl⟩
    ∀ (μ : Measure ((κ.pointwiseMul (determinantTwist (r := r+1) H c))).Extension) [μ.IsHaarMeasure],
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (τ : Representation ℂ ((κ.pointwiseMul (determinantTwist (r := r+1) H c))).Extension V)
      (ha : IsAdmissible τ) (hd : Module.finrank ℂ (fixedVectors τ D.lift.range) = 1),
      kpCoverStandardParameter (κ.pointwiseMul (determinantTwist (r := r+1) H c)) μ K hK ϖ τ ha hd E = Eigenvalues.ofTuple z ∧
      IsKPCharacterLift hn κ H c D ε τ π := by
  let := D.topology
  intro hp ht
  have := D.isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space F (r+1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F (r+1)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (r+1)
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  intro K hK
  let : MeasurableSpace ((κ.pointwiseMul (determinantTwist (r := r+1) H c))).Extension := borel _
  have : BorelSpace ((κ.pointwiseMul (determinantTwist (r := r+1) H c))).Extension := ⟨rfl⟩
  intro μ hμ
  exact ⟨_, _, _, (P.principalSeries hn).obj.representation, hp.2.2.1, hp.2.2.2,
    IsKPTameTupleSeries.standardParameter hϖ hD hζ hn1 hA H c hH hσt E e he he'
      hp.1 μ hp.2.2.1 hp.2.1 hp.2.2.2, ht⟩

end Langlands.KazhdanPatterson
namespace Langlands.KazhdanPatterson.KPTraceCoverData

open _root_.MeasureTheory Langlands.Global NumberField IsDedekindDomain Langlands.Automorphic
open KTheory GlobalClassFieldTheory.Reciprocity Langlands.Correspondence Langlands.Unramified
open GeneralLinear.Iwasawa (diagonalUnits IsUniformizingElement)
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

/-- The character comparison on the ordered irreducible principal series pairs
at one tame place. -/
def TameSeriesTransfer : Prop :=
  letI := (D).topology
  ∀ (z : Fin (r+1) → ℂˣ) (P : KPPrincipalSeriesCharacter σ D εv),
    Monotone (fun j => ‖(z j : ℂ)‖) → C.IsTameSeriesPair v hv e z P →
    IsKPCharacterLift hn (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v 0 C.hc C.ρ)
      Hv c D εv (P.principalSeries hn).obj.representation (kpCompletionPrincipalSeries v (e v) z)

variable [CompactSpace (AdeleQuotient K)]

private theorem hasParameter_mk :
    letI := (D).topology
    letI : MeasurableSpace G := borel _
    ∀ (μ : Measure G) [μ.IsHaarMeasure] (ϖ : Fvˣ) (S : CuspidalOperatorRealization K r)
      (u : Eigenvalues (r+1)) {Wt W : Type} [AddCommGroup Wt] [Module ℂ Wt] [AddCommGroup W]
      [Module ℂ W] (τt : Representation ℂ G Wt) (τ : Representation ℂ (GeneralLinear (r+1) Fv) W)
      (ha : IsAdmissible τt) (hd : Module.finrank ℂ (fixedVectors τt (D).lift.range) = 1),
      C.tameModelParameter v hv μ ϖ τt ha hd = u →
      IsCuspidalRealizationLocalComponent S v
        (τ.comp (Matrix.GeneralLinearGroup.map (e v).toRingHom)) →
      IsKPCharacterLift hn (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v 0 C.hc C.ρ)
        Hv c D εv τt τ → C.HasTameLiftParameter v hv e μ ϖ S u := by
  let := (D).topology
  let : MeasurableSpace G := borel _
  intro μ _ ϖ S u Wt W _ _ _ _ τt τ ha hd hu hl ht
  exact ⟨Wt, W, inferInstance, inferInstance, inferInstance, inferInstance, τt, τ, ha, hd,
    hu.symm, hl, ht⟩

theorem TameSeriesTransfer.hasParameter (he : Continuous (e v) ∧ Continuous (e v).symm)
    (ht : C.TameSeriesTransfer v hv e) (S : CuspidalOperatorRealization K r)
    (u : Eigenvalues (r+1)) (z : Fin (r+1) → ℂˣ) (P : KPPrincipalSeriesCharacter σ D εv)
    (hz : Eigenvalues.ofTuple z = u) (hm : Monotone (fun j => ‖(z j : ℂ)‖))
    (hp : C.IsTameSeriesPair v hv e z P) (hl : IsCuspidalRealizationLocalComponent S v
      ((kpCompletionPrincipalSeries v (e v) z).comp (Matrix.GeneralLinearGroup.map (e v).toRingHom))) :
    letI := (D).topology
    letI : MeasurableSpace G := borel _
    ∀ (μ : Measure G) [μ.IsHaarMeasure] (ϖ : Fvˣ),
      IsUniformizingElement (ValuativeRel.valuation Fv) ϖ →
      C.HasTameLiftParameter v hv e μ ϖ S u := by
  let := (D).topology
  let : MeasurableSpace G := borel _
  intro μ hμ ϖ hϖ
  have he₁ : @Continuous _ _ (E).canonicalTopologicalData.topology
      (inferInstanceAs (TopologicalSpace Fv)) (e v) := by
    rw [← completion_topology_eq v]
    exact he.1
  have he₂ : @Continuous _ _ (inferInstanceAs (TopologicalSpace Fv))
      (E).canonicalTopologicalData.topology (e v).symm := by
    rw [← completion_topology_eq v]
    exact he.2
  have hdiag (a b : Fin (r+1) → Fvˣ) :
      σ (diagonalUnits a, diagonalUnits b) = torusPairing Hv c a b := by
    rw [kpFinitePlaceTwistedCocycle_apply]
    exact WeilHilbertSymbol.kpFinitePlaceLocalCocycle_diagonal hζ c C.hc C.ρ C.hcoeff v a b
  obtain ⟨V, _, _, τ, ha, hd, hu, hc⟩ := tupleWitness (P := P) (z := z)
    (κ := WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v 0 C.hc C.ρ)
    hϖ Hv c (C.tameSplit_normalized v hv) (primitiveRoots_finitePlaceCompletion_nonempty hζ v)
    (kpFinitePlace_residueNormalizedAbsoluteValue_natCast v hv) (kpFinitePlace_rootsOfUnity_pow v)
    (Or.inr rfl) hdiag E (e v) he₁ he₂ (kpCompletionPrincipalSeries v (e v) z)
    hp.2 (ht z P hm hp) μ
  exact hasParameter_mk C v hv e μ ϖ S u τ (kpCompletionPrincipalSeries v (e v) z)
    ha hd (hu.trans hz) hl hc

/-- Character comparison for the ordered series pairs suffices for the
prescribed cuspidal parameter, with no choice of ordering left in the conclusion. -/
theorem hasTameLiftParameter_of_seriesTransfer
    (hgcd : Int.gcd (n : ℤ) (((r + 1 : ℕ) : ℤ) * (1 + 2 * c) - 1) = 1)
    {V : Finset (Global.FinitePlace K)} (i : KPSphericalCuspidalFamily n r e V)
    (w : {u // u ∉ V})
    (hw : (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n)
    (he : Continuous (e w.val) ∧ Continuous (e w.val).symm)
    (ht : C.TameSeriesTransfer w.val hw e) :
    letI := (C.tameSplit w.val hw).topology
    letI : MeasurableSpace (kpFinitePlaceTwistedCocycle hζ w.val c C.hc C.ρ).Extension := borel _
    ∀ (μ : Measure (kpFinitePlaceTwistedCocycle hζ w.val c C.hc C.ρ).Extension) [μ.IsHaarMeasure]
      (ϖ : (HeightOneSpectrum.adicAbv K w.val).Completionˣ),
      IsUniformizingElement (ValuativeRel.valuation _) ϖ →
      C.HasTameLiftParameter w.val hw e μ ϖ i.val.1 (i.parameters w) := by
  let := (C.tameSplit w.val hw).topology
  let : MeasurableSpace (kpFinitePlaceTwistedCocycle hζ w.val c C.hc C.ρ).Extension := borel _
  intro μ hμ ϖ hϖ
  obtain ⟨z, P, hz, hm, hp, hl⟩ := C.exists_cuspidal_tameSeriesPair e hgcd i w hw he
  exact TameSeriesTransfer.hasParameter C w.val hw e he ht i.val.1 (i.parameters w)
    z P hz hm hp hl μ ϖ hϖ

end Langlands.KazhdanPatterson.KPTraceCoverData

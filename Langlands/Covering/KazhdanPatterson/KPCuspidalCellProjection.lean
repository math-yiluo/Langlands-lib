import Langlands.Covering.KazhdanPatterson.KPFiniteCellProjection
import Langlands.Covering.KazhdanPatterson.KPTameSeriesPair

/-! # Matched finite projection for a cuspidal parameter at a tame place -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson.KPTraceCoverData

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
local notation "hnv" => kpFinitePlace_natCast_ne_zero (n := n) v
local notation "κ" => WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v 0 C.hc C.ρ
open BaseChange
variable [CompactSpace (AdeleQuotient K)]
open scoped Classical
open private tameDiagonal from Langlands.Covering.KazhdanPatterson.KPTameSeriesPair

/-- A tuple realizing the given component and parameter, and one uniformizer,
serve all finite competitor sets. Only the interpolation coefficients vary. -/
def HasCuspidalCellProjection (R : CuspidalOperatorRealization K r) (u : Eigenvalues (r+1)) : Prop :=
  letI := (D).topology
  letI : Fintype (rootsOfUnity n Fv) := Fintype.ofFinite _
  ∃ (z : Fin (r+1) → ℂˣ) (ϖ : Fvˣ), Eigenvalues.ofTuple z = u ∧ FML.ord Fv (ϖ : Fv) = 1 ∧
    IsCuspidalRealizationLocalComponent R v
      ((kpCompletionPrincipalSeries v (e v) z).comp (Matrix.GeneralLinearGroup.map (e v).toRingHom)) ∧
    ∃ (he : @Continuous _ _ (E).canonicalTopologicalData.topology
        (inferInstanceAs (TopologicalSpace Fv)) (e v))
      (he' : @Continuous _ _ (inferInstanceAs (TopologicalSpace Fv))
        (E).canonicalTopologicalData.topology (e v).symm),
    ∀ (S : Set (AutomorphicObject.{0,0} E r.succPNat)) (T : Set (KPCellCompetitor σ D εv)),
      S.Finite → T.Finite → ∃ a : StrictWeight (r+1) →₀ ℂ,
      IsKPFiniteCellProjection E (e v) he he' hnv κ Hv c D εv z S T
        (kpInterpolatedCellTest ϖ a) (kpInterpolatedCoverTest σ D (εv).val ϖ a)

omit [CompactSpace (AdeleQuotient K)] in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
private theorem projectPair (hr : 1 < r+1) (h1 : KPMezoAssumptionOne n (r+1) c)
    (he₁ : @Continuous _ _ (E).canonicalTopologicalData.topology
      (inferInstanceAs (TopologicalSpace Fv)) (e v))
    (he₂ : @Continuous _ _ (inferInstanceAs (TopologicalSpace Fv))
      (E).canonicalTopologicalData.topology (e v).symm)
    {ϖ : Fvˣ} (hϖ : ValuativeRel.valuation Fv (ϖ : Fv) < 1) (hord : FML.ord Fv (ϖ : Fv) = 1)
    (z : Fin (r+1) → ℂˣ) (Q : KPPrincipalSeriesCharacter σ D εv)
    (hQ : C.IsTameSeriesPair v hv e z Q) :
    letI := (D).topology
    letI : Fintype (rootsOfUnity n Fv) := Fintype.ofFinite _
    IsKPCharacterLift hnv κ Hv c D εv (Q.principalSeries hnv).obj.representation
      (kpCompletionPrincipalSeries v (e v) z) →
    ∀ (S : Set (AutomorphicObject.{0,0} E r.succPNat)) (T : Set (KPCellCompetitor σ D εv)),
      S.Finite → T.Finite → ∃ a : StrictWeight (r+1) →₀ ℂ,
      IsKPFiniteCellProjection E (e v) he₁ he₂ hnv κ Hv c D εv z S T
        (kpInterpolatedCellTest ϖ a) (kpInterpolatedCoverTest σ D (εv).val ϖ a) := by
  let := (D).topology
  let : Fintype (rootsOfUnity n Fv) := Fintype.ofFinite _
  have : CharZero Fv := charZero_of_injective_algebraMap (algebraMap K Fv).injective
  intro hlQ S T hS hT
  exact exists_kpFiniteCellProjection (CompletionPadic.padicField v) (e v) he₁ he₂
    (F := Fv) (n := n) (r := r) (c := c) (hc := C.hc (.inl v)) (hn := hnv)
    (hA := kpFinitePlace_rootsOfUnity_pow v) (H := Hv)
    (ψ := kpFinitePlaceKernelCharacter hζ v C.ρ)
    (primitiveRoots_finitePlaceCompletion_nonempty hζ v) (.inr rfl)
    (WeilHilbertSymbol.kpFinitePlaceKernelCharacter_defect hζ v C.ρ C.hcoeff) hr h1
    (kpFinitePlace_residueNormalizedAbsoluteValue_natCast v hv) hϖ hord
    D (C.tameSplit_normalized v hv) (tameDiagonal C v)
    εv z Q hQ.2.1 hQ.1 hQ.2.2.1 hlQ S T hS hT

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
private theorem projectComponent (hr : 1 < r+1) (h1 : KPMezoAssumptionOne n (r+1) c)
    (he : Continuous (e v) ∧ Continuous (e v).symm)
    (R : CuspidalOperatorRealization K r) (u : Eigenvalues (r+1))
    (z : Fin (r+1) → ℂˣ) (Q : KPPrincipalSeriesCharacter σ D εv)
    (hz : Eigenvalues.ofTuple z = u)
    (hQ : C.IsTameSeriesPair v hv e z Q)
    (hl : IsCuspidalRealizationLocalComponent R v
      ((kpCompletionPrincipalSeries v (e v) z).comp (Matrix.GeneralLinearGroup.map (e v).toRingHom))) :
    letI := (D).topology
    IsKPCharacterLift hnv κ Hv c D εv (Q.principalSeries hnv).obj.representation
      (kpCompletionPrincipalSeries v (e v) z) → C.HasCuspidalCellProjection v hv e R u := by
  let := (D).topology
  intro hlQ
  obtain ⟨x, hx0, hx⟩ := FML.ord_surjective_nonzero Fv 1
  let ϖ := Units.mk0 x hx0
  have hord : FML.ord Fv (ϖ : Fv) = 1 := hx
  have hϖ := GeneralLinear.PositiveSpherical.isUniformizingElement_of_ord_eq_one hord
  have he₁ : @Continuous _ _ (padicField v).canonicalTopologicalData.topology
      (inferInstanceAs (TopologicalSpace Fv)) (e v) := by
    rw [← completion_topology_eq v]
    exact he.1
  have he₂ : @Continuous _ _ (inferInstanceAs (TopologicalSpace Fv))
      (padicField v).canonicalTopologicalData.topology (e v).symm := by
    rw [← completion_topology_eq v]
    exact he.2
  refine ⟨z, ϖ, hz, hord, hl, he₁, he₂, ?_⟩
  exact C.projectPair v hv e hr h1 he₁ he₂ hϖ.1 hord z Q hQ hlQ

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
/-- Given character transfer for ordered series pairs at a tame place, the cuspidal tuple
admits simultaneous matched projection on finite sets of competitors. -/
theorem hasCuspidalCellProjection_of_transfer (hr : 1 < r+1) (h1 : KPMezoAssumptionOne n (r+1) c)
    {V : Finset (Global.FinitePlace K)} (i : KPSphericalCuspidalFamily n r e V)
    (w : {u // u ∉ V})
    (hw : (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n)
    (he : Continuous (e w.val) ∧ Continuous (e w.val).symm)
    (ht : let v := w.val
      letI := (C.tameSplit v hw).topology
      ∀ (z : Fin (r+1) → ℂˣ) (Q : KPPrincipalSeriesCharacter
          (kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ) (C.tameSplit v hw)
          (kpFinitePlaceCoefficientCharacter hζ v C.ε.val C.ε.property)),
        Monotone (fun j => ‖(z j : ℂ)‖) → C.IsTameSeriesPair v hw e z Q →
        IsKPCharacterLift (kpFinitePlace_natCast_ne_zero v)
          (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v 0 C.hc C.ρ)
          (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v) c (C.tameSplit v hw)
          (kpFinitePlaceCoefficientCharacter hζ v C.ε.val C.ε.property)
          (Q.principalSeries (kpFinitePlace_natCast_ne_zero v)).obj.representation
          (kpCompletionPrincipalSeries v (e v) z)) :
    C.HasCuspidalCellProjection w.val hw e i.val.1 (i.parameters w) := by
  have hgcd := (h1 _ hr le_rfl).2
  obtain ⟨z, Q, hz, hm, hQ, hl⟩ := C.exists_cuspidal_tameSeriesPair e hgcd i w hw he
  exact C.projectComponent w.val hw e hr h1 he i.val.1 (i.parameters w) z Q hz hQ hl (ht z Q hm hQ)

end Langlands.KazhdanPatterson.KPTraceCoverData

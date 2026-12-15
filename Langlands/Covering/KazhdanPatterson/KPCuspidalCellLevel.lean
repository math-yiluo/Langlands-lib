import Langlands.Covering.KazhdanPatterson.KPCellProjectionLevel
import Langlands.Covering.KazhdanPatterson.KPCuspidalCellProjection
import Langlands.Covering.KazhdanPatterson.KPTameTupleLift

/-! # Cuspidal cell projection at fixed levels -/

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
local notation "Fv" => (HeightOneSpectrum.adicAbv K v).Completion
local notation "Hv" => WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v
local notation "D" => C.tameSplit v hv
local notation "εv" => kpFinitePlaceCoefficientCharacter hζ v C.ε.val C.ε.property
local notation "E" => CompletionPadic.padicField v
local notation "hnv" => kpFinitePlace_natCast_ne_zero (n := n) v
local notation "κ" => WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v 0 C.hc C.ρ
open BaseChange
open GeneralLinear.BlockShape
local notation "I" => (singletons (r+1)).leviCongruenceOpenSubgroup Fv
variable [CompactSpace (AdeleQuotient K)]
open scoped Classical

/-- The component and tuple realize the prescribed parameter, and the trace
identities hold on competitor sets finite at the two cell levels. -/
def HasCuspidalCellLevel (R : CuspidalOperatorRealization K r) (u : Eigenvalues (r+1)) : Prop :=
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
      {A ∈ S | Nontrivial (fixedVectors (kpCellOrdinaryModel E A (e v) he he') (I).toSubgroup)}.Finite →
      {X ∈ T | Nontrivial (fixedVectors X.val.obj.representation ((D).liftSubgroup I))}.Finite →
      ∃ a : StrictWeight (r+1) →₀ ℂ, IsKPFiniteCellProjection E (e v) he he' hnv κ Hv c D εv z S T
        (kpInterpolatedCellTest ϖ a) (kpInterpolatedCoverTest σ D (εv).val ϖ a)


set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem HasCuspidalCellProjection.atLevel
    {R : CuspidalOperatorRealization K r} {u : Eigenvalues (r+1)}
    (h : C.HasCuspidalCellProjection v hv e R u) : C.HasCuspidalCellLevel v hv e R u := by
  let := (D).topology
  let : Fintype (rootsOfUnity n Fv) := Fintype.ofFinite _
  obtain ⟨z, ϖ, hz, hord, hl, he, he', h⟩ := h
  exact ⟨z, ϖ, hz, hord, hl, he, he',
    kpCellProjectionAtLevel_of_finite (F := Fv) (n := n) (r := r) E (e v) he he' hnv κ Hv c D εv z ϖ h⟩


set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- Apply tame tuple transfer at a place outside the exceptional set. -/
theorem hasCuspidalCellProjection (hr : 1 < r+1) (h1 : KPMezoAssumptionOne n (r+1) c)
    {V : Finset (Global.FinitePlace K)} (i : KPSphericalCuspidalFamily n r e V)
    (w : {u // u ∉ V})
    (hw : (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n)
    (he : Continuous (e w.val) ∧ Continuous (e w.val).symm)
    : C.HasCuspidalCellProjection w.val hw e i.val.1 (i.parameters w) := by
  exact C.hasCuspidalCellProjection_of_transfer e hr h1 i w hw he
    (fun z Q hm hQ => C.tameSeriesTransfer w.val hw e (h1 _ hr le_rfl).2 he z Q hm hQ)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- A cuspidal component outside the exceptional set admits matched tests
on arbitrary competitor sets finite at the two levels. -/
theorem hasCuspidalCellLevel (hr : 1 < r+1) (h1 : KPMezoAssumptionOne n (r+1) c)
    {V : Finset (Global.FinitePlace K)} (i : KPSphericalCuspidalFamily n r e V)
    (w : {u // u ∉ V})
    (hw : (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n)
    (he : Continuous (e w.val) ∧ Continuous (e w.val).symm)
    : C.HasCuspidalCellLevel w.val hw e i.val.1 (i.parameters w) := by
  exact HasCuspidalCellProjection.atLevel C w.val hw e (C.hasCuspidalCellProjection e hr h1 i w hw he)

end Langlands.KazhdanPatterson.KPTraceCoverData

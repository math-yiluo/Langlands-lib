import Langlands.Covering.KazhdanPatterson.KPFixedCentrePairedCancellation
import Langlands.Covering.KazhdanPatterson.KPFixedCentreWeakExistence

/-! # A criterion using the paired cancellations -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 13000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 600000
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory HarmonicAnalysis Hecke
open Classification (HasScalarCharacter)
open scoped Classical
attribute [local instance] trivialCoefficientAction
namespace KPTraceCoverData
open KTheory Global NumberField IsDedekindDomain GlobalClassFieldTheory.Reciprocity Automorphic
open NormalizedTwoCocycle.Extension (projection)
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
  LocalFieldTopology.generalLinear_t2Space LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace
variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {n r : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
open JacquetLanglands GeneralLinear BaseChange Langlands.Analysis CharacterSeparation Filter
open scoped _root_.InnerProductSpace
local notation "P" => Global.FinitePlace K
local notation "F" => fun v : P => (HeightOneSpectrum.adicAbv K v).Completion
local notation "T" => fun v : P => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "κ" => fun v : P => WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v 0 C.hc C.ρ
local notation "H" => fun v : P => WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v
local notation "ε" => fun v : P => kpFinitePlaceCoefficientCharacter hζ v C.ε.val C.ε.property
local notation "D" => C.datum
local notation "Z" => Subgroup.center (D).cocycle.Extension
local notation "σ" => C.rationalLift
private local instance (v : P) : Fintype (rootsOfUnity n ((F) v)) := Fintype.ofFinite _
private local instance (v : P) : CharZero ((F) v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective
private local instance (v : P) : MeasurableSpace (GeneralLinear (r+1) ((F) v)) := borel _
private local instance (v : P) : BorelSpace (GeneralLinear (r+1) ((F) v)) := ⟨rfl⟩
private local instance (v : P) : MeasurableSpace ((F) v)ˣ := borel _
private local instance (v : P) : BorelSpace ((F) v)ˣ := ⟨rfl⟩

omit [CompactSpace (AdeleQuotient K)] in
/-- At a fixed finite place transfer can use the splitting chosen for
the local character identity. -/
theorem detPowerTransfer_change_split (v : P) (R R' : LocalSplitData (projection ((T) v)))
    (h : HasKPDetPowerTransfer (kpFinitePlace_natCast_ne_zero v) ((κ) v) ((H) v) c R ((ε) v)) :
    HasKPDetPowerTransfer (kpFinitePlace_natCast_ne_zero v) ((κ) v) ((H) v) c R' ((ε) v) := by
  let := C.topology
  have he := kpLocalTopology_eq (C.isHomeomorph_twisted v R) (C.isHomeomorph_twisted v R')
  unfold HasKPDetPowerTransfer at h ⊢
  rw [he] at h
  exact h

/-- Given local lifts, matched powers and switching transfer, the absence
of a full member forces the two paired identities on the family. -/
theorem lift_or_pairedCancellation (hr : 0 < r)
    (S : KPLinearIndex K r)
    (hpw : C.HasMatchedSourcePowers S)
    {χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ} {Ω : Z →* ℂˣ}
    (hχ : S.val.HasCentralCharacter χ)
    (hΩ : letI := C.topology; IsKPCompatibleCentralCharacter hζ c C.hc C.ρ C.hJ C.s C.hs C.rationalLift C.ε.val χ Ω)
    (a b w : P) (hab : b ≠ a) (haw : w ≠ a) (hbw : b ≠ w)
    (e : ∀ v : P, FiniteCompletion K v ≃+* (F) v)
    (he : ∀ v, Continuous (e v) ∧ Continuous (e v).symm)
    (heK : ∀ v (u : K), e v (algebraMap K (FiniteCompletion K v) u) = algebraMap K ((F) v) u)
    (hl : C.HasFiniteCharacterLifts e S.val Ω)
    (hsc : HasKPSupercuspidalSource a (e a) S.val) (hsq : HasKPAuxiliaryDiscreteSeries b (e b) S.val)
    (hsw : HasKPAuxiliaryDiscreteSeries w (e w) S.val) (hm : C.HasSwitchingTransfer S a b w) :
    letI := C.topology
    letI := C.group
    letI := (D).adelicTopology
    letI := (D).adelic_isTopologicalGroup C.levels
    ∀ {δ : Measure (KPAutomorphicQuotient D σ)} (hδ : IsKPQuotientRightInvariant D σ δ),
    δ ≠ 0 → IsFiniteMeasure δ →
    ∀ (𝓑 : Set (Submodule ℂ (Lp ℂ 2 δ))),
    (∀ X ∈ 𝓑, IsIrreducibleSubrepresentation (kpL2RightAction δ hδ) X) →
    𝓑.Pairwise (fun X Y => X ⟂ Y) → (sSup 𝓑).topologicalClosure = discretePart (kpL2RightAction δ hδ) →
    (∃ X ∈ 𝓑, C.HasExactExceptions hδ Ω e S.val ∅ X) ∨ C.HasPairedCancellation hδ Ω e S.val b w 𝓑 := by
  let := C.topology
  have hf := eventually_cofinite.mp (IsKPOrdinaryGood.cofinite (n := n) S)
  let Y := insert a (insert b (insert w hf.toFinset))
  let i : Y := ⟨a,Finset.mem_insert_self ..⟩
  let j : Y := ⟨b,Finset.mem_insert_of_mem (Finset.mem_insert_self ..)⟩
  let k : Y := ⟨w,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))⟩
  have hji : j ≠ i := fun h => hab (congrArg Subtype.val h)
  have hki : k ≠ i := fun h => haw (congrArg Subtype.val h)
  have hjk : j ≠ k := fun h => hbw (congrArg Subtype.val h)
  have hout (v : P) (hv : v ∉ Y) : IsKPOrdinaryGood n S v := by
    by_contra hn
    exact hv (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (hf.mem_toFinset.mpr hn))))
  choose R V gV mV A gA mA ρ τ ht using fun v : Y => hl v.val
  have hR (v : Y) (ha : v ≠ i) : HasKPDetPowerTransfer (kpFinitePlace_natCast_ne_zero v.val)
      ((κ) v.val) ((H) v.val) c (R v) ((ε) v.val) := by
    have hva : v.val ≠ a := fun h => ha (Subtype.ext h)
    have hbad : v.val = b ∨ v.val = w ∨ ¬ IsKPOrdinaryGood n S v.val := by
      have hv : v.val = b ∨ v.val = w ∨ v.val ∈ hf.toFinset := by
        simpa only [Y, Finset.mem_insert, hva, false_or] using v.property
      exact hv.imp_right fun h => h.imp_right (fun h' => hf.mem_toFinset.mp h')
    obtain ⟨R',hR⟩ := hm v.val hva hbad
    exact C.detPowerTransfer_change_split v.val R' (R v) hR
  have ha : GeneralLinear.IsSupercuspidal (τ i) := by
    obtain ⟨U,_,_,π,hπ,hi,hc⟩ := hsc
    obtain ⟨f⟩ := hπ.nonempty_equiv (e a) (ht i).1 hi (ht i).2.2.2.2.1
    exact GeneralLinear.isSupercuspidal_of_equiv f hc
  have hb : IsEssentiallySquareIntegrable (τ j) := by
    obtain ⟨U,_,_,π,hπ,hi,hc⟩ := hsq
    obtain ⟨f⟩ := hπ.nonempty_equiv (e b) (ht j).1 hi (ht j).2.2.2.2.1
    exact (isEssentiallySquareIntegrable_iff_of_equiv f).mp hc
  have hw : IsEssentiallySquareIntegrable (τ k) := by
    obtain ⟨U,_,_,π,hπ,hi,hc⟩ := hsw
    obtain ⟨f⟩ := hπ.nonempty_equiv (e w) (ht k).1 hi (ht k).2.2.2.2.1
    exact (isEssentiallySquareIntegrable_iff_of_equiv f).mp hc
  intro δ hδ hn hfin 𝓑 hB ho hd
  have hfam := C.commonEllipticComparisons hr S hpw hχ hΩ (fun v hv => (hout v hv).2)
    (fun v hv => (hout v hv).1) i e he heK τ R ρ ht ha hδ hn hfin 𝓑 hB ho hd
  have transfer (v : Y) : C.HasFreePlaceTransfer R i v := fun t ht _ => hR t ht
  apply or_iff_not_imp_left.mpr
  exact hfam.pairedCancellation C hδ Ω e S.val i j k hji hki hjk τ R ρ ht hb hw (transfer j) (transfer k) 𝓑

end KPTraceCoverData
end Langlands.KazhdanPatterson

namespace Langlands.KazhdanPatterson.KPTraceCoverData
open _root_.MeasureTheory Global NumberField IsDedekindDomain Automorphic KTheory
open Langlands.Analysis Filter
open GlobalClassFieldTheory.Reciprocity
open scoped _root_.InnerProductSpace Classical
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
  {n r : ℕ} [NeZero n] {hζ : (primitiveRoots n K).Nonempty} {c : ℤ}
  (C : KPTraceCoverData hζ (r+1) c)
local notation "P" => Global.FinitePlace K
private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
variable {δ : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
  (hδ : IsKPQuotientRightInvariant C.datum C.rationalLift δ)
  (Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ)
  (e : ∀ v : Global.FinitePlace K, FiniteCompletion K v ≃+* (NumberField.HeightOneSpectrum.adicAbv K v).Completion)
  (S : CuspidalOperatorRealization K r) (a b w : Global.FinitePlace K)
local notation "A" => Submodule ℂ (Lp ℂ 2 δ)

/-- In one complete orthogonal family, full lifts are isolated and no
paired cancellation occurs. -/
def HasPairedControl : Prop :=
  ∃ 𝓑 : Set A, (∀ X ∈ 𝓑, IsIrreducibleSubrepresentation (kpL2RightAction δ hδ) X) ∧
    𝓑.Pairwise (fun X Y => X ⟂ Y) ∧ (sSup 𝓑).topologicalClosure = discretePart (kpL2RightAction δ hδ) ∧
    C.HasLiftIsolation hδ Ω e S a b 𝓑 ∧
    ¬ C.HasPairedCancellation hδ Ω e S b w 𝓑

/-- Under local existence, matched powers and switching transfer, a single
complete family with the two spectral conditions is necessary and sufficient. -/
theorem uniqueFiniteLift_iff_pairedControl (hr : 0 < r)
    (hsplit : CuspidalPairPoles.IsTrivialOnSplitCentre S)
    (hpw : C.HasMatchedSourcePowers ⟨S,hsplit⟩)
    {χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ} (hχ : S.HasCentralCharacter χ)
    (hΩ : IsKPCompatibleCentralCharacter hζ c C.hc C.ρ C.hJ C.s C.hs C.rationalLift C.ε.val χ Ω)
    (hab : b ≠ a) (haw : w ≠ a) (hbw : b ≠ w)
    (he : ∀ v, Continuous (e v) ∧ Continuous (e v).symm)
    (heK : ∀ v (x : K), e v (algebraMap K (FiniteCompletion K v) x) =
      algebraMap K (NumberField.HeightOneSpectrum.adicAbv K v).Completion x)
    (hl : C.HasFiniteCharacterLifts e S Ω)
    (hsc : HasKPSupercuspidalSource a (e a) S)
    (ha : HasKPAuxiliaryDiscreteSeries a (e a) S) (hb : HasKPAuxiliaryDiscreteSeries b (e b) S)
    (hw : HasKPAuxiliaryDiscreteSeries w (e w) S) (hm : C.HasSwitchingTransfer ⟨S,hsplit⟩ a b w)
    (hn : δ ≠ 0) (hf : IsFiniteMeasure δ) :
    C.HasUniqueFiniteLift hδ e S Ω a b ↔ C.HasPairedControl hδ Ω e S a b w := by
  constructor
  · intro hu
    obtain ⟨𝓑,hB,ho,hd⟩ := exists_orthogonal_irreducible_family (kpL2RightAction δ hδ)
      (fun g x => (kpL2RightTranslate δ hδ g).norm_map x)
    exact ⟨𝓑,hB,ho,hd,(hu.isolation C hδ Ω e S a b w haw hbw ha hb 𝓑).1,
      hu.no_pairedCancellation C hδ Ω e S haw hbw ha hb⟩
  rintro ⟨𝓑,hB,ho,hd,hi,hctrl⟩
  obtain ⟨X,hx,hlx⟩ := (C.lift_or_pairedCancellation hr ⟨S,hsplit⟩ hpw hχ hΩ a b w hab haw hbw
    e he heK hl hsc hb hw hm hδ hn hf 𝓑 hB ho hd).resolve_right hctrl
  exact hi.uniqueFiniteLift C hδ Ω e S a b 𝓑 hB ho hd hx hlx

end Langlands.KazhdanPatterson.KPTraceCoverData

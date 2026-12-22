import Langlands.Covering.KazhdanPatterson.KPFixedCentreLiftIsolation
import Langlands.Covering.KazhdanPatterson.KPFixedCentreEllipticEscape

/-! # Character finiteness and isolation in a discrete decomposition -/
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

/-- Either ordering of the two discrete series places suffices for the
finite exceptional type criterion. -/
theorem lift_of_finiteExceptionalTypes (hr : 0 < r)
    (S : KPLinearIndex K r)
    (hpw : C.HasMatchedSourcePowers S)
    {χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ} {Ω : Z →* ℂˣ}
    (hχ : S.val.HasCentralCharacter χ)
    (hΩ : letI := C.topology; IsKPCompatibleCentralCharacter hζ c C.hc C.ρ C.hJ C.s C.hs C.rationalLift C.ε.val χ Ω)
    (a b w : P) (hab : b ≠ a) (haw : w ≠ a) (hbw : b ≠ w)
    (e : ∀ v : P, FiniteCompletion K v ≃+* (F) v)
    (he : ∀ v, Continuous (e v) ∧ Continuous (e v).symm)
    (heK : ∀ v (u : K), e v (algebraMap K (FiniteCompletion K v) u) = algebraMap K ((F) v) u)
    (hmet : ∀ v, IsKPIrreducibleMeticLocalComponent n S.val v (e v))
    (hl : KPIrreducibleMeticLocalComponentLiftStatement)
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
    (C.HasFiniteExceptionalTypes hδ Ω e S.val b w 𝓑 ∨ C.HasFiniteExceptionalTypes hδ Ω e S.val w b 𝓑) →
    ∃ X ∈ 𝓑, C.HasExactExceptions hδ Ω e S.val ∅ X := by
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
  have hdata (v : Y) : ∃ R : LocalSplitData (projection ((T) v.val)),
      v ≠ i → HasKPDetPowerTransfer (kpFinitePlace_natCast_ne_zero v.val)
        ((κ) v.val) ((H) v.val) c R ((ε) v.val) := by
    by_cases ha : v = i
    · exact ⟨(C.exists_twistedSplitting v.val).some, fun h => (h ha).elim⟩
    have hva : v.val ≠ a := fun h => ha (Subtype.ext h)
    have hbad : v.val = b ∨ v.val = w ∨ ¬ IsKPOrdinaryGood n S v.val := by
      have hv : v.val = b ∨ v.val = w ∨ v.val ∈ hf.toFinset := by
        simpa only [Y, Finset.mem_insert, hva, false_or] using v.property
      exact hv.imp_right fun h => h.imp_right (fun h' => hf.mem_toFinset.mp h')
    obtain ⟨R,hR⟩ := hm v.val hva hbad
    exact ⟨R,fun _ => hR⟩
  choose R hR using hdata
  choose A gA mA τ hτ using fun v : Y => hmet v.val
  have ht (v : Y) := IsKPCompatibleCentralCharacter.localTargets
    hζ c C.hc C.ρ C.hJ C.s C.hs v.val C.ε.property hΩ hl kpGoodRegularSupport kpCharacterLocalIntegrability
    hr C.hcoeff hχ (hmet v.val) (he v.val) (heK v.val) (A v) (τ v) (hτ v).1 (hτ v).2.2 (R v)
  choose V gV mV ρ hρ using ht
  have ha : GeneralLinear.IsSupercuspidal (τ i) := by
    obtain ⟨U,_,_,π,hπ,hi,hc⟩ := hsc
    obtain ⟨f⟩ := hπ.nonempty_equiv (e a) (hτ i).1 hi (hτ i).2.2
    exact GeneralLinear.isSupercuspidal_of_equiv f hc
  have hb : IsEssentiallySquareIntegrable (τ j) := by
    obtain ⟨U,_,_,π,hπ,hi,hc⟩ := hsq
    obtain ⟨f⟩ := hπ.nonempty_equiv (e b) (hτ j).1 hi (hτ j).2.2
    exact (isEssentiallySquareIntegrable_iff_of_equiv f).mp hc
  have hw : IsEssentiallySquareIntegrable (τ k) := by
    obtain ⟨U,_,_,π,hπ,hi,hc⟩ := hsw
    obtain ⟨f⟩ := hπ.nonempty_equiv (e w) (hτ k).1 hi (hτ k).2.2
    exact (isEssentiallySquareIntegrable_iff_of_equiv f).mp hc
  intro δ hδ hn hfin 𝓑 hB ho hd
  have hfam := C.commonEllipticComparisons hr S hpw hχ hΩ (fun v hv => (hout v hv).2)
    (fun v hv => (hout v hv).1) i e he heK τ R ρ (fun v => ⟨(hτ v).1,hρ v⟩) ha hδ hn hfin 𝓑 hB ho hd
  have transfer (v : Y) : C.HasFreePlaceTransfer R i v := fun t ht _ => hR t ht
  rintro (h|h)
  · exact hfam.lift C hδ Ω e S.val i j k hji hki hjk τ R ρ (fun v => ⟨(hτ v).1,hρ v⟩)
      hb hw (transfer j) (transfer k) 𝓑 hΩ.2.2.1 h
  · exact hfam.lift C hδ Ω e S.val i k j hki hji hjk.symm τ R ρ (fun v => ⟨(hτ v).1,hρ v⟩)
      hw hb (transfer k) (transfer j) 𝓑 hΩ.2.2.1 h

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
local notation "Ell" => fun v : P => IsKPFinitePlaceEllipticComponent hζ v c C.hc C.ρ C.hJ C.s C.hs
  C.ε.val C.ε.property δ hδ
local notation "L" => fun v : P => IsKPFinitePlaceGlobalLift hζ v c C.hc C.ρ C.hJ C.s C.hs
  C.ε.val C.ε.property e δ hδ S

/-- There is a complete orthogonal family with isolation and finite
exceptional types for at least one ordering of the auxiliary places. -/
def HasExceptionalControl : Prop :=
  ∃ 𝓑 : Set A, (∀ X ∈ 𝓑, IsIrreducibleSubrepresentation (kpL2RightAction δ hδ) X) ∧
    𝓑.Pairwise (fun X Y => X ⟂ Y) ∧ (sSup 𝓑).topologicalClosure = discretePart (kpL2RightAction δ hδ) ∧
    C.HasLiftIsolation hδ Ω e S a b 𝓑 ∧
    (C.HasFiniteExceptionalTypes hδ Ω e S b w 𝓑 ∨ C.HasFiniteExceptionalTypes hδ Ω e S w b 𝓑)

/-- Under uniqueness, no member can miss only `w` since it would already
lift at both places required for the uniqueness clause. -/
theorem HasUniqueFiniteLift.finiteExceptionalTypes (haw : w ≠ a) (hbw : b ≠ w)
    (ha : HasKPAuxiliaryDiscreteSeries a (e a) S) (hb : HasKPAuxiliaryDiscreteSeries b (e b) S)
    (hu : C.HasUniqueFiniteLift hδ e S Ω a b) (𝓑 : Set A) :
    C.HasFiniteExceptionalTypes hδ Ω e S w b 𝓑 := by
  apply HasFiniteExceptionalTypes.of_double
  intro Y _ hy
  exfalso
  obtain ⟨J,_,_,hl,hj⟩ := hu
  have he := hj Y hy.1 hy.2.1 (LiftsOutside.eventually C e S hδ hy.2.2.1)
    (C.elliptic_of_auxiliary_lift a hδ e S ha (hy.2.2.1 ⟨a,by simpa using haw.symm⟩))
    (C.elliptic_of_auxiliary_lift b hδ e S hb (hy.2.2.1 ⟨b,by simpa using hbw⟩))
  exact (hy.2.2.2 w (Finset.mem_singleton_self _)).1 (he.symm ▸ hl w)

/-- Under local existence, matched powers and switching transfer, a single
complete family with the two spectral conditions is necessary and sufficient. -/
theorem uniqueFiniteLift_iff_exceptionalControl (hr : 0 < r)
    (hsplit : CuspidalPairPoles.IsTrivialOnSplitCentre S)
    (hpw : C.HasMatchedSourcePowers ⟨S,hsplit⟩)
    {χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ} (hχ : S.HasCentralCharacter χ)
    (hΩ : IsKPCompatibleCentralCharacter hζ c C.hc C.ρ C.hJ C.s C.hs C.rationalLift C.ε.val χ Ω)
    (hab : b ≠ a) (haw : w ≠ a) (hbw : b ≠ w)
    (he : ∀ v, Continuous (e v) ∧ Continuous (e v).symm)
    (heK : ∀ v (x : K), e v (algebraMap K (FiniteCompletion K v) x) =
      algebraMap K (NumberField.HeightOneSpectrum.adicAbv K v).Completion x)
    (hmet : ∀ v, IsKPIrreducibleMeticLocalComponent n S v (e v))
    (hl : KPIrreducibleMeticLocalComponentLiftStatement)
    (hsc : HasKPSupercuspidalSource a (e a) S)
    (ha : HasKPAuxiliaryDiscreteSeries a (e a) S) (hb : HasKPAuxiliaryDiscreteSeries b (e b) S)
    (hw : HasKPAuxiliaryDiscreteSeries w (e w) S) (hm : C.HasSwitchingTransfer ⟨S,hsplit⟩ a b w)
    (hn : δ ≠ 0) (hf : IsFiniteMeasure δ) :
    C.HasUniqueFiniteLift hδ e S Ω a b ↔ C.HasExceptionalControl hδ Ω e S a b w := by
  constructor
  · intro hu
    obtain ⟨𝓑,hB,ho,hd⟩ := exists_orthogonal_irreducible_family (kpL2RightAction δ hδ)
      (fun g x => (kpL2RightTranslate δ hδ g).norm_map x)
    exact ⟨𝓑,hB,ho,hd,(hu.isolation C hδ Ω e S a b w haw hbw ha hb 𝓑).1,
      Or.inr (hu.finiteExceptionalTypes C hδ Ω e S a b w haw hbw ha hb 𝓑)⟩
  rintro ⟨𝓑,hB,ho,hd,hi,hctrl⟩
  obtain ⟨X,hx,hlx⟩ := C.lift_of_finiteExceptionalTypes hr ⟨S,hsplit⟩ hpw hχ hΩ a b w hab haw hbw
    e he heK hmet hl hsc hb hw hm hδ hn hf 𝓑 hB ho hd hctrl
  exact hi.uniqueFiniteLift C hδ Ω e S a b 𝓑 hB ho hd hx hlx

end Langlands.KazhdanPatterson.KPTraceCoverData

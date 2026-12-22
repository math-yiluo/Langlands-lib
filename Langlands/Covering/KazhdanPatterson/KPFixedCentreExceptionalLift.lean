import Langlands.Covering.KazhdanPatterson.KPFixedCentrePowerLift
import Langlands.Covering.KazhdanPatterson.KPFixedCentreWeakExistence
import Langlands.Global.FiniteAdelicGL.OpenSubgroupInduction

/-! # Lifting with transfer only at exceptional finite places -/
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

/-- The source has an integral fixed vector and the degree is a local unit. -/
def IsKPOrdinaryGood (n : ℕ) (S : KPLinearIndex K r) (v : P) : Prop :=
  HeightOneSpectrum.adicAbv K v (n : K) = 1 ∧ ∃ φ : S.val.realization.Space, φ ≠ 0 ∧
    ∀ k ∈ FiniteAdelicGL.localIntegral K (r+1) v, S.val.realization.localRepresentation v k φ = φ

/-- Away from the two auxiliary places, require transfer in some splitting
only where the ordinary outside conditions fail. -/
def HasExceptionalTransfer (S : KPLinearIndex K r) (a b : P) : Prop :=
  ∀ v : P, v ≠ a → v ≠ b → ¬ IsKPOrdinaryGood n S v →
    ∃ R : LocalSplitData (projection ((T) v)),
      HasKPDetPowerTransfer (kpFinitePlace_natCast_ne_zero v) ((κ) v) ((H) v) c R ((ε) v)

attribute [local instance] localRestrictionRationalGroup localRestrictionContinuousGroup
  localRestrictionSmoothGroup localRestrictionFormGroup localRestrictionStableGroup
  localRestrictionRealizationGroup in
theorem IsKPOrdinaryGood.cofinite (S : KPLinearIndex K r) :
    ∀ᶠ v in Filter.cofinite, IsKPOrdinaryGood n S v := by
  obtain ⟨f,hf⟩ := exists_ne (0 : S.val.Space)
  filter_upwards [eventually_adicAbv_eq_one (Nat.cast_ne_zero.mpr (NeZero.ne n) : (n : K) ≠ 0),
    FiniteAdelicGL.eventually_fixed_localIntegral S.val.realization.finiteRepresentation_isSmooth f]
    with v hn hu
  exact ⟨hn,f,hf,hu⟩

theorem HasExceptionalTransfer.of_coprime (S : KPLinearIndex K r) (a b : P)
    (h : ∀ i, 1 < i → i ≤ r+1 → Nat.Coprime n i) : C.HasExceptionalTransfer S a b := by
  intro v _ _ _
  obtain ⟨R⟩ := C.exists_twistedSplitting v
  exact ⟨R, HasKPDetPowerTransfer.of_coprime h (Nat.succ_pos _)
    (primitiveRoots_finitePlaceCompletion_nonempty hζ v) (kpFinitePlace_natCast_ne_zero v)
    ((κ) v) ((H) v) R ((ε) v)⟩

/-- Use the local existence theorem in splittings adapted to the exceptional
places and obtain a lift outside `b` in the given discrete decomposition. -/
theorem liftOffPlace_of_exceptionalTransfer (hr : 0 < r)
    (S : KPLinearIndex K r)
    (hpw : C.HasMatchedSourcePowers S)
    {χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ} {Ω : Z →* ℂˣ}
    (hχ : S.val.HasCentralCharacter χ)
    (hΩ : letI := C.topology; IsKPCompatibleCentralCharacter hζ c C.hc C.ρ C.hJ C.s C.hs C.rationalLift C.ε.val χ Ω)
    (a b : P) (hab : b ≠ a)
    (e : ∀ v : P, FiniteCompletion K v ≃+* (F) v)
    (he : ∀ v, Continuous (e v) ∧ Continuous (e v).symm)
    (heK : ∀ v (u : K), e v (algebraMap K (FiniteCompletion K v) u) = algebraMap K ((F) v) u)
    (hmet : ∀ v, IsKPIrreducibleMeticLocalComponent n S.val v (e v))
    (hl : KPIrreducibleMeticLocalComponentLiftStatement)
    (hsc : HasKPSupercuspidalSource a (e a) S.val) (hsq : HasKPAuxiliaryDiscreteSeries b (e b) S.val)
    (hm : C.HasExceptionalTransfer S a b) :
    letI := C.topology
    letI := C.group
    letI := (D).adelicTopology
    letI := (D).adelic_isTopologicalGroup C.levels
    ∀ {δ : Measure (KPAutomorphicQuotient D σ)} (hδ : IsKPQuotientRightInvariant D σ δ),
    δ ≠ 0 → IsFiniteMeasure δ →
    ∀ (𝓑 : Set (Submodule ℂ (Lp ℂ 2 δ))),
    (∀ X ∈ 𝓑, IsIrreducibleSubrepresentation (kpL2RightAction δ hδ) X) →
    𝓑.Pairwise (fun X Y => X ⟂ Y) → (sSup 𝓑).topologicalClosure = discretePart (kpL2RightAction δ hδ) →
    C.HasLiftOffPlace Ω e S.val b hδ 𝓑 := by
  let := C.topology
  have hf := eventually_cofinite.mp (IsKPOrdinaryGood.cofinite (n := n) S)
  let Y := insert a (insert b hf.toFinset)
  let i : Y := ⟨a,Finset.mem_insert_self ..⟩
  let j : Y := ⟨b,Finset.mem_insert_of_mem (Finset.mem_insert_self ..)⟩
  have hout (v : P) (hv : v ∉ Y) : IsKPOrdinaryGood n S v := by
    by_contra hn
    exact hv (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hf.mem_toFinset.mpr hn)))
  have hdata (v : Y) : ∃ R : LocalSplitData (projection ((T) v.val)),
      v ≠ i → v ≠ j → HasKPDetPowerTransfer (kpFinitePlace_natCast_ne_zero v.val)
        ((κ) v.val) ((H) v.val) c R ((ε) v.val) := by
    by_cases ha : v = i
    · exact ⟨(C.exists_twistedSplitting v.val).some, fun h => (h ha).elim⟩
    by_cases hb : v = j
    · exact ⟨(C.exists_twistedSplitting v.val).some, fun _ h => (h hb).elim⟩
    have hva : v.val ≠ a := fun h => ha (Subtype.ext h)
    have hvb : v.val ≠ b := fun h => hb (Subtype.ext h)
    have hbad : v.val ∈ hf.toFinset := by
      simpa only [Y, Finset.mem_insert, hva, hvb, false_or] using v.property
    obtain ⟨R,hR⟩ := hm v.val hva hvb (hf.mem_toFinset.mp hbad)
    exact ⟨R,fun _ _ => hR⟩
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
  intro δ hδ
  exact C.liftOffPlace_of_matchedPowers hr S hpw hχ hΩ (fun v hv => (hout v hv).2)
    (fun v hv => (hout v hv).1) i j (fun h => hab (congrArg Subtype.val h)) e he heK
    τ R ρ (fun v => ⟨(hτ v).1,hρ v⟩) hR ha hb hδ

end KPTraceCoverData
end Langlands.KazhdanPatterson

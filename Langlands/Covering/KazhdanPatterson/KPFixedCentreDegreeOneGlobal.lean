import Langlands.Covering.KazhdanPatterson.KPFixedCentreDegreeOneLocal
import Langlands.Covering.KazhdanPatterson.KPFixedCentreFiveNonelliptic

/-! # Fixed-centre lifts away from a prescribed auxiliary place -/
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
section General
variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {n r : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
private local instance (v : Global.FinitePlace K) : Fintype (rootsOfUnity n (HeightOneSpectrum.adicAbv K v).Completion) :=
  Fintype.ofFinite _
open JacquetLanglands GeneralLinear BaseChange Langlands.Analysis CharacterSeparation
open scoped _root_.InnerProductSpace
local notation "P" => Global.FinitePlace K
private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
variable {δ : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
  (hδ : IsKPQuotientRightInvariant C.datum C.rationalLift δ)
  (Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ)
  (e : ∀ v : Global.FinitePlace K, FiniteCompletion K v ≃+* (NumberField.HeightOneSpectrum.adicAbv K v).Completion)
  (S : CuspidalOperatorRealization K r)
local notation "L" => fun v : P => IsKPFinitePlaceGlobalLift hζ v c C.hc C.ρ C.hJ C.s C.hs
  C.ε.val C.ε.property e δ hδ S
local notation "A" => Submodule ℂ (Lp ℂ 2 δ)
local notation "F" => fun v : P => (HeightOneSpectrum.adicAbv K v).Completion

/-- A discrete lift away from `v` with a nonzero elliptic star value there
if the local identity actually fails. -/
def IsLiftAway (v : P) (X : A) : Prop :=
  C.IsWeakFixedCentreLift e S hδ Ω X ∧ (∀ u, u ≠ v → (L) u X) ∧
    (¬ (L) v X → C.HasEllipticStarComponent v Ω hδ X)

private theorem away_of_exact {v : P} {X : A} {B : Finset P}
    (h : C.HasExactExceptions hδ Ω e S B X) (hb : B ⊆ {v}) : C.IsLiftAway hδ Ω e S v X := by
  refine ⟨⟨h.1,h.2.1,LiftsOutside.eventually C e S hδ h.2.2.1⟩,
    fun u hu => h.2.2.1 ⟨u,fun hu' => hu (Finset.mem_singleton.mp (hb hu'))⟩,?_⟩
  intro hn
  exact (h.2.2.2 v (by by_contra he; exact hn (h.2.2.1 ⟨v,he⟩))).2

/-- Either auxiliary place can be the only possible failure. In the
absence of a full lift, the member can avoid any given set having only
finitely many elliptic types at that place. -/
theorem exists_liftAway_mem (a b w : P) (hr : 0 < r)
    (hsplit : CuspidalPairPoles.IsTrivialOnSplitCentre S)
    (hsph : IsCuspidalRealizationSphericalAtInfinity S)
    {χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ} (hχ : S.HasCentralCharacter χ)
    (hΩ : IsKPCompatibleCentralCharacter hζ c C.hc C.ρ C.hJ C.s C.hs C.rationalLift C.ε.val χ Ω)
    (hab : b ≠ a) (haw : w ≠ a) (hbw : b ≠ w)
    (he : ∀ v, Continuous (e v) ∧ Continuous (e v).symm)
    (heK : ∀ v (x : K), e v (algebraMap K (FiniteCompletion K v) x) =
      algebraMap K (NumberField.HeightOneSpectrum.adicAbv K v).Completion x)
    (hl : C.HasFiniteCharacterLifts e S Ω)
    (hsc : HasKPSupercuspidalSource a (e a) S)
    (hb : HasKPAuxiliaryDiscreteSeries b (e b) S)
    (hw : HasKPAuxiliaryDiscreteSeries w (e w) S) (hm : C.HasSwitchingTransfer ⟨S,hsplit⟩ a b w)
    (hn : δ ≠ 0) (hf : IsFiniteMeasure δ) (𝓑 : Set A)
    (hB : ∀ X ∈ 𝓑, IsIrreducibleSubrepresentation (kpL2RightAction δ hδ) X)
    (ho : 𝓑.Pairwise (fun X Y => X ⟂ Y)) (hd : (sSup 𝓑).topologicalClosure = discretePart (kpL2RightAction δ hδ)) :
    ∀ v, v = b ∨ v = w → ∀ E : Set A, C.HasFiniteEllipticTypes v hδ E →
    ∃ X ∈ 𝓑, C.IsLiftAway hδ Ω e S v X ∧ (X ∈ E → (L) v X) := by
  intro v hv E he'
  have hpw := C.hasMatchedSourcePowers_of_archPowers hr ⟨S,hsplit⟩ hsph kpTraceArchPowers
  rcases C.lift_or_positivePairedCancellation hr ⟨S,hsplit⟩ hpw hχ hΩ a b w hab haw hbw
    e he heK hl hsc hb hw hm hδ hn hf 𝓑 hB ho hd with ⟨X,hx,hX⟩|hp
  · exact ⟨X,hx,C.away_of_exact hδ Ω e S hX (Finset.empty_subset _),fun _ => hX.2.2.1 ⟨v,by simp⟩⟩
  have h5 := hp.five C hδ Ω e S hbw hΩ.2.2.1 hl hb hw
  have hem (u : P) : C.HasFiniteEllipticTypes u hδ ∅ := ⟨by simp,fun _ _ _ => by simp⟩
  rcases hv with rfl|rfl
  · obtain ⟨X,hx,hne,hX,_⟩ := h5 E ∅ he' (hem w)
    exact ⟨X,hx,C.away_of_exact hδ Ω e S hX (Finset.Subset.refl _),fun h => (hne h).elim⟩
  · obtain ⟨_,_,_,_,Y,hy,hne,hY,_⟩ := h5 ∅ E (hem b) he'
    exact ⟨Y,hy,C.away_of_exact hδ Ω e S hY (Finset.Subset.refl _),fun h => (hne h).elim⟩

end General

section DegreeOne
open Langlands.Analysis
variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
  {r : ℕ} {hζ : (primitiveRoots 1 K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
local notation "P" => Global.FinitePlace K
private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
variable {δ : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
  (hδ : IsKPQuotientRightInvariant C.datum C.rationalLift δ)
  (Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ)
  (e : ∀ v : Global.FinitePlace K, FiniteCompletion K v ≃+* (NumberField.HeightOneSpectrum.adicAbv K v).Completion)
  (S : CuspidalOperatorRealization K r)
local notation "A" => Submodule ℂ (Lp ℂ 2 δ)

/-- In covering degree one no additional transfer or local existence
hypotheses are needed. The two choices may yield different subspaces. -/
theorem exists_liftAway_degreeOne (a b w : P) (hr : 0 < r)
    (hsplit : CuspidalPairPoles.IsTrivialOnSplitCentre S)
    (hsph : IsCuspidalRealizationSphericalAtInfinity S)
    {χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ} (hχ : S.HasCentralCharacter χ)
    (hΩ : IsKPCompatibleCentralCharacter hζ c C.hc C.ρ C.hJ C.s C.hs C.rationalLift C.ε.val χ Ω)
    (hab : b ≠ a) (haw : w ≠ a) (hbw : b ≠ w)
    (he : ∀ v, Continuous (e v) ∧ Continuous (e v).symm)
    (heK : ∀ v (x : K), e v (algebraMap K (FiniteCompletion K v) x) =
      algebraMap K (NumberField.HeightOneSpectrum.adicAbv K v).Completion x)
    (hmet : ∀ v, IsKPIrreducibleMeticLocalComponent 1 S v (e v))
    (hsc : HasKPSupercuspidalSource a (e a) S)
    (hb : HasKPAuxiliaryDiscreteSeries b (e b) S)
    (hw : HasKPAuxiliaryDiscreteSeries w (e w) S)
    (hn : δ ≠ 0) (hf : IsFiniteMeasure δ) :
    ∀ v, v = b ∨ v = w → ∃ X, C.IsLiftAway hδ Ω e S v X := by
  intro v hv
  have hl := C.finiteCharacterLifts_degreeOne e (fun u => (he u).2) heK S hχ hΩ hmet
  have hm := HasSwitchingTransfer.of_coprime C ⟨S,hsplit⟩ a b w (fun i _ _ => Nat.coprime_one_left i)
  obtain ⟨𝓑,hB,ho,hd⟩ := exists_orthogonal_irreducible_family (kpL2RightAction δ hδ)
    (fun g x => (kpL2RightTranslate δ hδ g).norm_map x)
  obtain ⟨X,_,hX,_⟩ := C.exists_liftAway_mem hδ Ω e S a b w hr hsplit hsph hχ hΩ hab haw hbw
    he heK hl hsc hb hw hm hn hf 𝓑 hB ho hd v hv ∅ ⟨by simp,fun _ _ _ => by simp⟩
  exact ⟨X,hX⟩

end DegreeOne
end KPTraceCoverData
end Langlands.KazhdanPatterson

import Langlands.Covering.KazhdanPatterson.KPFixedCentreDoubleTriple
import Langlands.Covering.KazhdanPatterson.KPFixedCentreDoubleSpan

/-! # Matching the elliptic competitors by finiteness at the opposite place -/
set_option Elab.async false
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
namespace Langlands.KazhdanPatterson.KPTraceCoverData

open _root_.MeasureTheory Global Filter KTheory NumberField IsDedekindDomain
open NormalizedTwoCocycle.Extension (projection)
open HarmonicAnalysis HarmonicAnalysis.Distribution GeneralLinear GlobalClassFieldTheory.Reciprocity Automorphic
open scoped Classical
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_totallyDisconnectedSpace

variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
set_option quotPrecheck false
local notation "P" => Global.FinitePlace K
local notation "G" => fun v => GeneralLinear (r+1) (HeightOneSpectrum.adicAbv K v).Completion
local notation "Tw" => fun v => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "W" => fun v => NormalizedTwoCocycle.Extension ((Tw) v)
private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance : TopologicalSpace C.datum.cocycle.Extension := C.datum.adelicTopology

variable [CompactSpace (AdeleQuotient K)]
  {χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ} {Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ}
  (e : ∀ v : HeightOneSpectrum (𝓞 K),
    FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion)
  (R : CuspidalOperatorRealization K r)
variable {δ : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
  (hδ : IsKPQuotientRightInvariant C.datum C.rationalLift δ)

local notation "Ell" => fun v : P => IsKPFinitePlaceEllipticComponent hζ v c C.hc C.ρ C.hJ C.s C.hs
  C.ε.val C.ε.property δ hδ
local notation "Lift" => fun v : P => IsKPFinitePlaceGlobalLift hζ v c C.hc C.ρ C.hJ C.s C.hs
  C.ε.val C.ε.property e δ hδ R

open JacquetLanglands Langlands.Analysis Langlands.Analysis.OperatorIdeals
open scoped _root_.InnerProductSpace
local notation "A" => Submodule ℂ (Lp ℂ 2 δ)
local notation "ι" => fun v : P => kpFinitePlaceTwistedAdelicEmbedding hζ v c C.hc C.ρ C.hJ C.s C.hs

/-- Among weak lifts nonelliptic at `b` and `w` and matching outside a
common finite set omitting `a`, impose finiteness at either place after
fixing a detecting test at the other. -/
def HasFiniteDoubleTypes (Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ)
    (a b w : P) (𝓑 : Set A) : Prop :=
  ∀ Y : Finset P, a ∉ Y →
    C.HasFiniteOppositeTypes hδ b w (C.doubleNonelliptic e R hδ Ω b w Y 𝓑) ∧
    C.HasFiniteOppositeTypes hδ w b (C.doubleNonelliptic e R hδ Ω b w Y 𝓑)

variable {a b w : Global.FinitePlace K} {𝓑 : Set (Submodule ℂ (Lp ℂ 2 δ))}

theorem HasFiniteDoubleTypes.symm (h : C.HasFiniteDoubleTypes e R hδ Ω a b w 𝓑) :
    C.HasFiniteDoubleTypes e R hδ Ω a w b 𝓑 := by
  intro Y hY
  have he : C.doubleNonelliptic e R hδ Ω w b Y 𝓑 = C.doubleNonelliptic e R hδ Ω b w Y 𝓑 := by
    ext J
    simp only [doubleNonelliptic,Set.mem_ofPred_eq]
    exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => and_comm
  rw [he]
  exact (h Y hY).symm

/-- In the sequence alternative, one test at `w` detects every member,
contradicting finiteness of the opposite characters at `b`. -/
theorem HasNonellipticAlternative.single_of_finite
    (h : C.HasNonellipticAlternative e R hδ Ω a b w 𝓑)
    (hbw : b ≠ w) (ha : HasKPAuxiliaryDiscreteSeries a (e a) R)
    (hm : C.HasAtMostOneCompetitor e R hδ Ω a w 𝓑)
    (hfin : ∀ Y : Finset P, a ∉ Y → C.HasFiniteOppositeTypes hδ b w
      (C.doubleNonelliptic e R hδ Ω b w Y 𝓑)) :
    ∃ J ∈ 𝓑, C.HasSingleRayException e R hδ Ω w J := by
  obtain ⟨S,V,gV,mV,U,gU,mU,ρ,τ,ht,ν,hν,h'⟩ := h
  rcases h' with ⟨J,hJ,_,he,_,hn,hr⟩ | ⟨Y,t,hY,htest,_,f,hf,_,hp⟩
  · exact ⟨J,hJ,he,hn,S w,V,gV,mV,U,gU,mU,ρ,τ,ht,ν w,hν w,hr⟩
  exfalso
  have inj {i j : ℕ} (h' : f i = f j) : i = j := by
    by_contra ne
    exact hp b hbw (hf 0).1.2.2.2.1 ne (by rw [h'])
  have ea (i : ℕ) : (Ell) a (f i) := C.elliptic_of_auxiliary_lift _ hδ e R ha
    ((hf i).1.2.1.1.2 a (Finset.mem_singleton_self _))
  obtain ⟨N,hN⟩ : ∃ N : ℕ, ∀ k : ℕ, ¬ (Ell) w (f (N + k)) := by
    by_cases hex : ∃ i, (Ell) w (f i)
    · obtain ⟨i,hi⟩ := hex
      refine ⟨i+1,?_⟩
      intro k hk
      let j := i + 1 + k
      have he := hm ⟨f i,(hf i).1.1⟩ ⟨f j,(hf j).1.1⟩ (hf i).1.2.1.1.1 (hf j).1.2.1.1.1 (ea i) (ea j) hi hk
      have he' : i = i + 1 + k := inj (congrArg Subtype.val he)
      omega
    exact ⟨0,fun k hk => hex ⟨_,hk⟩⟩
  let : ∀ v : P, TopologicalSpace ((W) v) := fun v => (S v).topology
  let : ∀ v : P, MeasurableSpace ((W) v) := fun _ => borel _
  have : ∀ v : P, IsTopologicalGroup ((W) v) := fun v => (S v).isTopologicalGroup
  have : ∀ v : P, T2Space ((W) v) := fun v => (S v).t2Space
  have : ∀ v : P, LocallyCompactSpace ((W) v) := fun v => (S v).locallyCompactSpace
  have : ∀ v : P, TotallyDisconnectedSpace ((W) v) := fun v => (S v).totallyDisconnectedSpace
  have : ∀ v : P, BorelSpace ((W) v) := fun _ => ⟨rfl⟩
  have : ∀ v, (ν v).IsHaarMeasure := hν
  have hf' := hfin Y hY (S b) (S w) (ν b) (ν w) t htest
  let p := fun k : ℕ => kpIsotypicCharacter (ν b) hδ ((ι) b) (f (N+k))
  have hpinj : Function.Injective p := by
    intro i j heq
    by_contra ne
    exact hp b hbw (hf 0).1.2.2.2.1 (show N + i ≠ N + j by omega) heq
  apply Set.infinite_range_of_injective hpinj
  apply hf'.subset
  rintro _ ⟨k,rfl⟩
  obtain ⟨⟨hj,hi,hb,_,hnt⟩,ho⟩ := hf (N+k)
  exact ⟨f (N+k),⟨⟨hj,hi.1.1,fun v => ho v.val v.property,hb,hN k⟩,hnt⟩,rfl⟩

/-- A single exception at `w` accounts for the unique possible weak lift
elliptic at `a,b`. In particular every such lift matches at `b`. -/
theorem HasAtMostOneCompetitor.matches_of_single
    (hm : C.HasAtMostOneCompetitor e R hδ Ω a b 𝓑)
    (haw : w ≠ a) (hbw : b ≠ w) (ha : HasKPAuxiliaryDiscreteSeries a (e a) R)
    (hb : HasKPAuxiliaryDiscreteSeries b (e b) R)
    (hs : ∃ J ∈ 𝓑, C.HasSingleRayException e R hδ Ω w J)
    {I : A} (hi : I ∈ 𝓑) (hw : C.IsWeakFixedCentreLift e R hδ Ω I)
    (hea : (Ell) a I) (heb : (Ell) b I) : (Lift) b I := by
  obtain ⟨J,hj,⟨h₁,h₂,hout,_⟩,_⟩ := hs
  have la := hout ⟨a,fun h' => haw (Finset.mem_singleton.mp h').symm⟩
  have lb := hout ⟨b,fun h' => hbw (Finset.mem_singleton.mp h')⟩
  have he := hm ⟨I,hi⟩ ⟨J,hj⟩ hw ⟨h₁,h₂,LiftsOutside.eventually C e R hδ hout⟩ hea
    (C.elliptic_of_auxiliary_lift a hδ e R ha la) heb (C.elliptic_of_auxiliary_lift b hδ e R hb lb)
  have hij : I = J := congrArg Subtype.val he
  exact hij.symm ▸ lb

variable (𝓑 : Set (Submodule ℂ (Lp ℂ 2 δ))) (hB : ∀ J ∈ 𝓑, IsIrreducibleSubrepresentation (kpL2RightAction δ hδ) J)
  (ho : 𝓑.Pairwise (fun X Y => X ⟂ Y)) (hd : (sSup 𝓑).topologicalClosure = discretePart (kpL2RightAction δ hδ))
variable [IsFiniteMeasure δ]
include hB ho hd in
/-- Failure of uniqueness forces both single exceptions under finite
opposite types and the two bounds in one complete family. -/
theorem HasAtMostOneCompetitor.singles_of_finite (hr : 0 < r)
    (he : ∀ v, Continuous (e v) ∧ Continuous (e v).symm)
    (heK : ∀ v (x : K), e v (algebraMap K (FiniteCompletion K v) x) =
      algebraMap K (HeightOneSpectrum.adicAbv K v).Completion x)
    (hR : CuspidalPairPoles.IsTrivialOnSplitCentre R) (hs : IsCuspidalRealizationSphericalAtInfinity R)
    (hmet : ∀ v, IsKPIrreducibleMeticLocalComponent n R v (e v))
    (hpw : C.HasMatchedSourcePowers ⟨R,hR⟩) (hne : δ ≠ 0) (hχ : R.HasCentralCharacter χ)
    (hΩ : IsKPCompatibleCentralCharacter hζ c C.hc C.ρ C.hJ C.s C.hs C.rationalLift C.ε.val χ Ω)
    (hl : C.HasFiniteCharacterLifts e R Ω)
    (a b : P) (hab : b ≠ a) (hc : HasKPSupercuspidalSource a (e a) R)
    (ha : HasKPAuxiliaryDiscreteSeries a (e a) R) (hb : HasKPAuxiliaryDiscreteSeries b (e b) R)
    (w : P) (haw : w ≠ a) (hbw : b ≠ w) (hw : HasKPAuxiliaryDiscreteSeries w (e w) R)
    (hm : C.HasAtMostOneCompetitor e R hδ Ω a b 𝓑) (hm' : C.HasAtMostOneCompetitor e R hδ Ω a w 𝓑)
    (hf : C.HasFiniteDoubleTypes e R hδ Ω a b w 𝓑)
    (hn : ¬ C.HasUniqueFiniteLift hδ e R Ω a b) :
    (∃ J ∈ 𝓑, C.HasSingleRayException e R hδ Ω b J) ∧
    (∃ J ∈ 𝓑, C.HasSingleRayException e R hδ Ω w J) := by
  have hn' : ¬ C.HasUniqueFiniteLift hδ e R Ω a w := by
    rintro ⟨Y,hy,hz,hl,_⟩
    obtain ⟨J,hj,_,he'⟩ := C.full_in_family e R hδ 𝓑 hB hd hy hz hl
    exact hn (hm.uniqueFiniteLift C e R hδ 𝓑 ha hb hj he' hB ho hd)
  have hw' := hm.nonelliptic C e R hδ 𝓑 hB ho hd hr he heK hR hs hmet hpw hne hχ hΩ hl a b hab hc ha hb hn w haw hw
  have hb' := hm'.nonelliptic C e R hδ 𝓑 hB ho hd hr he heK hR hs hmet hpw hne hχ hΩ hl a w haw hc ha hw hn' b hab hb
  exact ⟨HasNonellipticAlternative.single_of_finite C e R hδ hb' hbw.symm ha hm
      (fun Y hY => (HasFiniteDoubleTypes.symm C e R hδ hf Y hY).1),
    HasNonellipticAlternative.single_of_finite C e R hδ hw' hbw ha hm' (fun Y hY => (hf Y hY).1)⟩

end Langlands.KazhdanPatterson.KPTraceCoverData

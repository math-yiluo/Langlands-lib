import Langlands.Covering.KazhdanPatterson.KPFixedCentreDoubleTest

/-! # Two nonelliptic components and an exact pair of exceptions or infinitely many types -/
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

/-- A nonempty set `D` records failures to lift outside `b,w`, together with
those of `b,w` that lack a star value. Among weak lifts nonelliptic at both
places with at least one star value, all these types vary simultaneously. -/
def HasDoubleEscape (Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ) (a b w : P)
    (𝓑 : Set A) : Prop :=
  ∃ (S : ∀ v : P, LocalSplitData (projection ((Tw) v))),
    letI : ∀ v : P, TopologicalSpace ((W) v) := fun v => (S v).topology
    letI : ∀ v : P, MeasurableSpace ((W) v) := fun _ => borel _
    haveI : ∀ v : P, IsTopologicalGroup ((W) v) := fun v => (S v).isTopologicalGroup
    haveI : ∀ v : P, T2Space ((W) v) := fun v => (S v).t2Space
    haveI : ∀ v : P, LocallyCompactSpace ((W) v) := fun v => (S v).locallyCompactSpace
    haveI : ∀ v : P, TotallyDisconnectedSpace ((W) v) := fun v => (S v).totallyDisconnectedSpace
    haveI : ∀ v : P, BorelSpace ((W) v) := fun _ => ⟨rfl⟩
    ∃ (ν : ∀ v : P, Measure ((W) v)) (hν : ∀ v, (ν v).IsHaarMeasure),
    haveI : ∀ v, (ν v).IsHaarMeasure := hν
    ∃ (D : Finset P) (f : ℕ → A), D.Nonempty ∧ a ∉ D ∧ (b ∉ D ∨ w ∉ D) ∧
      (∀ k, f k ∈ 𝓑 ∧ C.IsWeakFixedCentreLift e R hδ Ω (f k) ∧ (Lift) a (f k) ∧
        ¬ (Ell) b (f k) ∧ ¬ (Ell) w (f k) ∧
        ∀ v, v ∉ D ↔ if v = b ∨ v = w then C.HasEllipticStarComponent v Ω hδ (f k)
          else (Lift) v (f k)) ∧
      ∀ v ∈ D, Function.Injective (fun k => kpIsotypicCharacter (ν v) hδ ((ι) v) (f k))

variable (𝓑 : Set (Submodule ℂ (Lp ℂ 2 δ))) (hB : ∀ J ∈ 𝓑, IsIrreducibleSubrepresentation (kpL2RightAction δ hδ) J)
  (ho : 𝓑.Pairwise (fun X Y => X ⟂ Y)) (hd : (sSup 𝓑).topologicalClosure = discretePart (kpL2RightAction δ hδ))

variable [IsFiniteMeasure δ]
include hB ho hd in
/-- Under the two competitor bounds, failure of the fixed-centre conclusion
forces simultaneous nonellipticity at `b,w`. Either both are exact exceptions
or there is a sequence with an injective character at each place in `D`. -/
theorem HasAtMostOneCompetitor.double_escape (hr : 0 < r)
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
    (hn : ¬ C.HasUniqueFiniteLift hδ e R Ω a b) :
    (∃ J ∈ 𝓑, C.HasExactExceptions hδ Ω e R {b,w} J ∧ ¬ (Ell) b J ∧ ¬ (Ell) w J) ∨
      C.HasDoubleEscape e R hδ Ω a b w 𝓑 := by
  obtain ⟨X,hXB,hX⟩ := C.exists_sectorExpansion_subset hδ 𝓑 hB ho hd Ω
  choose S E gE mE V gV mV ρ π₀ ht using hl
  obtain ⟨U,_,_,π,h⟩ := C.exists_sectorModels hX S
  let : ∀ v : P, TopologicalSpace ((W) v) := fun v => (S v).topology
  let : ∀ v : P, MeasurableSpace ((W) v) := fun _ => borel _
  have : ∀ v : P, IsTopologicalGroup ((W) v) := fun v => (S v).isTopologicalGroup
  have : ∀ v : P, T2Space ((W) v) := fun v => (S v).t2Space
  have : ∀ v : P, LocallyCompactSpace ((W) v) := fun v => (S v).locallyCompactSpace
  have : ∀ v : P, TotallyDisconnectedSpace ((W) v) := fun v => (S v).totallyDisconnectedSpace
  have : ∀ v : P, BorelSpace ((W) v) := fun _ => ⟨rfl⟩
  let ν : ∀ v : P, Measure ((W) v) := fun _ => Measure.haar
  have hν : ∀ v, (ν v).IsHaarMeasure := fun v => by unfold ν; infer_instance
  have hπ := fun j v => (h j v).1
  have hρ : ∀ v, IsAdmissible (ρ v) := fun v => (ht v).2.2.2.2.2.choose
  have hp := C.eventually_orbitalProducts_of_powers hδ e he heK R hR hs hpw hmet a b hab hc
    (Nat.succ_le_succ hr) hne hχ hΩ hX S π h ρ π₀ ht ν hπ hρ
  have ad (i : X) (v : P) : kpIsotypicCharacter (ν v) hδ ((ι) v) i.val =
      Character.distribution (ν v) (π i v) (hπ i v) :=
    kpIsotypicCharacter_eq (ν v) (hπ i v) (h i v).2.2.1 (h i v).2.1
  obtain ⟨Z,hZ,hprod⟩ := ((eventually_ge_atTop ({b,w} : Finset P)).and hp).exists
  let Y := Z.erase a
  have hbY : b ∈ Y := Finset.mem_erase.mpr ⟨hab,hZ (by simp)⟩
  have hwY : w ∈ Y := Finset.mem_erase.mpr ⟨haw,hZ (by simp)⟩
  have hls := HasOrbitalProducts.double_test C e R S ρ π₀ ht hδ π h hX hΩ.2.2.1 a Y
    (Finset.notMem_erase _ _) ⟨b,hbY⟩ ⟨w,hwY⟩ (fun he' => hbw (congrArg Subtype.val he')) ha hb hw
    (hm.mono C e R hδ 𝓑 hXB) (hm'.mono C e R hδ 𝓑 hXB) ν hπ hρ hprod
  rcases hls with ⟨i,hi⟩ | lists
  · exact (hn (hm.uniqueFiniteLift C e R hδ 𝓑 ha hb (hXB i.property) hi hB ho hd)).elim
  let M (i : X) (v : P) : Prop := if v = b ∨ v = w then C.HasEllipticStarComponent v Ω hδ i.val
    else (Lift) v i.val
  let Q (i : X) := C.IsWeakFixedCentreLift e R hδ Ω i.val ∧ (Lift) a i.val ∧
    ¬ (Ell) b i.val ∧ ¬ (Ell) w i.val ∧ (M i b ∨ M i w)
  have seq : HasKPTypeSequence Y a M (fun v i j => Nonempty ((π i v).Equiv (π j v))) Q := by
    refine HasKPTypeSequence.of_lists (by rintro v i j ⟨l⟩; exact ⟨l.symm⟩) ?_
    intro s
    obtain ⟨i,weak,hia,hout,hib,hiw,hl,hs'⟩ := lists s
    have mb : M i b ↔ C.HasEllipticStarComponent b Ω hδ i.val := by simp [M]
    have mw : M i w ↔ C.HasEllipticStarComponent w Ω hδ i.val := by simp [M]
    refine ⟨i,⟨⟨weak,hia,hib,hiw,?_⟩,?_⟩,?_⟩
    · rw [mb,mw]
      exact hs'.elim (fun h' => .inl h'.1) (fun h' => h'.elim (fun h'' => .inr h''.1) (fun h'' => .inl h''.1))
    · intro v hv
      have hv' : ¬ (v = b ∨ v = w) := fun h' => hv (h'.elim (fun h'' => h''.symm ▸ hbY) (fun h'' => h''.symm ▸ hwY))
      simpa only [M,ite_eq_right hv'] using hout ⟨v,hv⟩
    intro v _ hv
    by_cases hvb : v = b
    · subst v
      apply mb.mpr
      exact hs'.elim (fun h' => h'.1) (fun h' => h'.elim (fun h'' => (h''.2 hv).elim) (fun h'' => h''.1))
    by_cases hvw : v = w
    · subst v
      apply mw.mpr
      exact hs'.elim (fun h' => h'.2) (fun h' => h'.elim (fun h'' => h''.1) (fun h'' => (h''.2 hv).elim))
    simpa only [M,ite_eq_right (not_or.mpr ⟨hvb,hvw⟩)] using hl v hvb hvw hv
  obtain ⟨f,hf,hsame,hpair⟩ := seq
  let D := Y.filter (fun v => ¬ M (f 0) v)
  have mark (k : ℕ) (v : P) : v ∉ D ↔ M (f k) v := by
    rw [hsame]
    by_cases hy : v ∈ Y
    · simp [D,hy]
    · exact iff_of_true (fun h' => hy (Finset.mem_filter.mp h').1) ((hf 0).2 v hy)
  by_cases hD : D.Nonempty
  · right
    have had : a ∉ D := fun h' => Finset.notMem_erase _ _ (Finset.mem_filter.mp h').1
    refine ⟨S,ν,hν,D,fun k => (f k).val,hD,had,?_,?_,?_⟩
    · exact (hf 0).1.2.2.2.2.imp (mark 0 b).mpr (mark 0 w).mpr
    · intro k
      obtain ⟨hwk,hak,hbk,hwk',_⟩ := (hf k).1
      exact ⟨hXB (f k).property,hwk,hak,hbk,hwk',mark k⟩
    · intro v hv i j heq
      by_contra hij
      apply hpair v (fun h' => had (h' ▸ hv)) (Finset.mem_filter.mp hv).2 hij
      apply CharacterSeparation.nonempty_equiv_of_distribution_eq (ν v) (hπ (f i) v) (hπ (f j) v)
        (h (f i) v).2.1 (h (f j) v).2.1
      exact (ad (f i) v).symm.trans (heq.trans (ad (f j) v))
  left
  have hall (v : P) : M (f 0) v := (mark 0 v).mp fun hv => hD ⟨v,hv⟩
  obtain ⟨weak,_,hib,hiw,_⟩ := (hf 0).1
  refine ⟨(f 0).val,hXB (f 0).property,⟨weak.1,weak.2.1,?_,?_⟩,hib,hiw⟩
  · rintro ⟨v,hv⟩
    have hv' : ¬ (v = b ∨ v = w) := by simpa using hv
    simpa only [M,ite_eq_right hv'] using hall v
  · intro v hv
    have hv' : v = b ∨ v = w := by simpa using hv
    refine ⟨?_,by simpa only [M,ite_eq_left hv'] using hall v⟩
    rcases hv' with rfl | rfl
    · exact fun hv'' => hib (C.elliptic_of_auxiliary_lift _ hδ e R hb hv'')
    · exact fun hv'' => hiw (C.elliptic_of_auxiliary_lift _ hδ e R hw hv'')

end Langlands.KazhdanPatterson.KPTraceCoverData

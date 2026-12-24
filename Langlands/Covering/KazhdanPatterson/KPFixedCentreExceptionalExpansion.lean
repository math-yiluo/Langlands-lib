import Langlands.Covering.KazhdanPatterson.KPFixedCentreOppositeTypes
import Langlands.Covering.KazhdanPatterson.KPFixedCentreCrossExpansion

/-! # The trace expansion forced by failure of the fixed-centre lift -/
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

/-- A pair of single exceptions. The product of their characters at their
respective matching auxiliary places is detected and expands, with fixed
coefficients on elliptic power tests, in the doubly nonelliptic family. -/
def HasExceptionalExpansion (Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ)
    (a b w : P) (𝓑 : Set A) : Prop :=
  ∃ Jb ∈ 𝓑, C.HasSingleRayException e R hδ Ω b Jb ∧
  ∃ Jw ∈ 𝓑, C.HasSingleRayException e R hδ Ω w Jw ∧
  ∃ Y : Finset P, a ∉ Y ∧ b ∈ Y ∧ w ∈ Y ∧
  ∃ S : ∀ v : P, LocalSplitData (projection ((Tw) v)),
    letI : ∀ v : P, TopologicalSpace ((W) v) := fun v => (S v).topology
    letI : ∀ v : P, MeasurableSpace ((W) v) := fun _ => borel _
    haveI : ∀ v : P, IsTopologicalGroup ((W) v) := fun v => (S v).isTopologicalGroup
    haveI : ∀ v : P, T2Space ((W) v) := fun v => (S v).t2Space
    haveI : ∀ v : P, LocallyCompactSpace ((W) v) := fun v => (S v).locallyCompactSpace
    haveI : ∀ v : P, TotallyDisconnectedSpace ((W) v) := fun v => (S v).totallyDisconnectedSpace
    haveI : ∀ v : P, BorelSpace ((W) v) := fun _ => ⟨rfl⟩
    ∃ (ν : ∀ v : P, Measure ((W) v)) (hν : ∀ v, (ν v).IsHaarMeasure),
    haveI : ∀ v, (ν v).IsHaarMeasure := hν
    let T (v : P) := {g : SchwartzBruhat ((W) v) // Function.support g ⊆ kpEllipticPowerLocus ((Tw) v)}
    let φ (v : P) := kpIsotypicCharacter (ν v) hδ ((ι) v)
    let x (v : P) (ψ : Distribution ((W) v)) (g : T v) := ψ g.val
    (∃ g : T b, φ b Jw g.val ≠ 0) ∧ (∃ f : T w, φ w Jb f.val ≠ 0) ∧
    HasKPCrossExpansion (x b (φ b Jw)) (x w (φ w Jb)) (x b) (x w) (φ b) (φ w)
      {J ∈ C.doubleNonelliptic e R hδ Ω b w Y 𝓑 |
        C.HasEllipticStarComponent b Ω hδ J ∧ C.HasEllipticStarComponent w Ω hδ J}

/-- The exception at `w` alone contradicts uniqueness for `a,b`. -/
theorem HasUniqueFiniteLift.no_expansion {a b w : P} {𝓑 : Set A}
    (h : C.HasUniqueFiniteLift hδ e R Ω a b) (haw : w ≠ a) (hbw : b ≠ w)
    (ha : HasKPAuxiliaryDiscreteSeries a (e a) R) (hb : HasKPAuxiliaryDiscreteSeries b (e b) R) :
    ¬ C.HasExceptionalExpansion e R hδ Ω a b w 𝓑 := by
  obtain ⟨X,_,_,hl,hu⟩ := h
  rintro ⟨_,_,_,J,_,⟨⟨hj,hz,ho,hn⟩,_⟩,_⟩
  have la := ho ⟨a,fun h' => haw (Finset.mem_singleton.mp h').symm⟩
  have lb := ho ⟨b,fun h' => hbw (Finset.mem_singleton.mp h')⟩
  have he := hu J hj hz (LiftsOutside.eventually C e R hδ ho)
    (C.elliptic_of_auxiliary_lift a hδ e R ha la) (C.elliptic_of_auxiliary_lift b hδ e R hb lb)
  exact (hn w (Finset.mem_singleton_self _)).1 (he.symm ▸ hl w)

variable (𝓑 : Set (Submodule ℂ (Lp ℂ 2 δ))) (hB : ∀ J ∈ 𝓑, IsIrreducibleSubrepresentation (kpL2RightAction δ hδ) J)
  (ho : 𝓑.Pairwise (fun X Y => X ⟂ Y)) (hd : (sSup 𝓑).topologicalClosure = discretePart (kpL2RightAction δ hδ))
variable [IsFiniteMeasure δ]
include hB ho hd in
/-- With finite opposite types and the two competitor bounds in a complete
orthogonal family, the exceptional expansion is the exact obstruction. -/
theorem uniqueFiniteLift_iff_no_expansion (hr : 0 < r)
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
    (hf : C.HasFiniteDoubleTypes e R hδ Ω a b w 𝓑) :
    C.HasUniqueFiniteLift hδ e R Ω a b ↔ ¬ C.HasExceptionalExpansion e R hδ Ω a b w 𝓑 := by
  refine ⟨fun hu => hu.no_expansion C e R hδ haw hbw ha hb,?_⟩
  intro hnex
  by_contra hn
  apply hnex
  obtain ⟨sb,sw⟩ := hm.singles_of_finite C e R hδ 𝓑 hB ho hd hr he heK hR hs hmet hpw hne hχ hΩ hl
    a b hab hc ha hb w haw hbw hw hm' hf hn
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
  obtain ⟨Z,hZ,hprod⟩ := ((eventually_ge_atTop ({b,w} : Finset P)).and hp).exists
  let Y := Z.erase a
  have hbY : b ∈ Y := Finset.mem_erase.mpr ⟨hab,hZ (by simp)⟩
  have hwY : w ∈ Y := Finset.mem_erase.mpr ⟨haw,hZ (by simp)⟩
  have haY : a ∉ Y := Finset.notMem_erase _ _
  have hmatch (i : X) (hi : C.IsWeakFixedCentreLift e R hδ Ω i.val) (ea : (Ell) a i.val) :
      ((Ell) b i.val → (Lift) b i.val) ∧ ((Ell) w i.val → (Lift) w i.val) :=
    ⟨hm.matches_of_single C e R hδ haw hbw ha hb sw (hXB i.property) hi ea,
      hm'.matches_of_single C e R hδ hab hbw.symm ha hw sb (hXB i.property) hi ea⟩
  have hfull : ¬ ∃ i : X, C.HasExactExceptions hδ Ω e R ∅ i.val := by
    rintro ⟨i,hi⟩
    exact hn (hm.uniqueFiniteLift C e R hδ 𝓑 ha hb (hXB i.property) hi hB ho hd)
  obtain ⟨hfb,hfw⟩ := hf Y haY
  have hspan := HasOrbitalProducts.double_span C e R S ρ π₀ ht hδ π h hX 𝓑 hXB a Y haY
    ⟨b,hbY⟩ ⟨w,hwY⟩ (fun he' => hbw (congrArg Subtype.val he')) ha hb
    (hm.mono C e R hδ 𝓑 hXB) (hm'.mono C e R hδ 𝓑 hXB) hmatch hfull hfb hfw ν hπ hρ hprod
  obtain ⟨Jb,hjb,hbe⟩ := sb
  obtain ⟨Jw,hjw,hwe⟩ := sw
  let φ (v : P) := kpIsotypicCharacter (ν v) hδ ((ι) v)
  have ad (v : P) (J : A) (hz : HasKPCentralAction δ hδ Ω J) (hj : (Lift) v J) :
      φ v J = Character.distribution (ν v) (ρ v) (hρ v) :=
    kpIsotypicCharacter_eq (ν v) (hρ v)
      ((C.globalLift_iff_target_isotypic v e R (S v) Ω (ρ v) (π₀ v) (ht v) hz).mp hj) (ht v).2.2.1
  have eb := ad b Jw hwe.1.2.1 (hwe.1.2.2.1 ⟨b,fun h' => hbw (Finset.mem_singleton.mp h')⟩)
  have ew := ad w Jb hbe.1.2.1 (hbe.1.2.2.1 ⟨w,fun h' => hbw (Finset.mem_singleton.mp h').symm⟩)
  refine ⟨Jb,hjb,hbe,Jw,hjw,hwe,Y,haY,hbY,hwY,S,ν,hν,?_,?_,?_⟩
  · obtain ⟨g,hg,hn'⟩ := C.exists_detectingEllipticPower b e R S ρ π₀ ht hΩ.2.2.1 hb (ν b) (hρ b)
    exact ⟨⟨g,hg⟩,(congrArg (fun ψ : Distribution ((W) b) => ψ g) eb).trans_ne hn'⟩
  · obtain ⟨f,hf',hn'⟩ := C.exists_detectingEllipticPower w e R S ρ π₀ ht hΩ.2.2.1 hw (ν w) (hρ w)
    exact ⟨⟨f,hf'⟩,(congrArg (fun ψ : Distribution ((W) w) => ψ f) ew).trans_ne hn'⟩
  · apply HasKPCrossExpansion.of_span
    · intro f
      apply (hfb (S b) (S w) (ν b) (ν w) f.val f.property).subset
      rintro _ ⟨J,⟨hj,hn'⟩,rfl⟩
      exact ⟨J,⟨hj.1,hn'⟩,rfl⟩
    · intro g
      apply (hfw (S w) (S b) (ν w) (ν b) g.val g.property).subset
      rintro _ ⟨J,⟨hj,hn'⟩,rfl⟩
      exact ⟨J,⟨hj.1,hn'⟩,rfl⟩
    intro N hN g f
    change HasKPCrossSpan (fun k => φ b Jw (g k).val) (fun k => φ w Jb (f k).val) _ _ _
    rw [eb,ew]
    exact hspan N (fun k => (g k).val) (fun k => (f k).val) (fun k => (g k).property) (fun k => (f k).property)

end Langlands.KazhdanPatterson.KPTraceCoverData

import Langlands.Covering.KazhdanPatterson.KPFixedCentreRaySequence
import Langlands.Covering.KazhdanPatterson.KPFixedCentreSourcePowers
import Langlands.Covering.KazhdanPatterson.KPFixedCentreLiftIsolation
import Langlands.Covering.KazhdanPatterson.KPFixedCentreFiniteElliptic
import Langlands.Representation.Character.SeparationProof

/-! # Nonelliptic obstructions to the fixed-centre correspondence -/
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

/-- For an elliptic component, proportionality on elliptic powers
at a discrete series place forces the prescribed lift. -/
theorem lift_of_elliptic_ray (w : P) (hu : ∀ z, ‖(Ω z : ℂ)‖ = 1)
    (hd : HasKPAuxiliaryDiscreteSeries w (e w) R) {J : A}
    (hz : HasKPCentralAction δ hδ Ω J) (hj : (Ell) w J)
    (D : LocalSplitData (projection ((Tw) w))) {V U : Type}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
    (ρ : Representation ℂ ((W) w) V) (τ : Representation ℂ ((G) w) U)
    (ht : C.IsFixedCentreTarget w e R D Ω ρ τ) :
    letI := D.topology
    haveI := D.isTopologicalGroup
    haveI := D.t2Space
    haveI := D.locallyCompactSpace
    haveI := D.totallyDisconnectedSpace
    letI : MeasurableSpace ((W) w) := borel _
    haveI : BorelSpace ((W) w) := ⟨rfl⟩
    ∀ (ν : Measure ((W) w)) [ν.IsHaarMeasure],
    HasKPTraceRay (kpEllipticPowerLocus ((Tw) w)) (Character.distribution ν ρ ht.2.2.2.2.2.choose)
      (kpIsotypicCharacter ν hδ ((ι) w) J) → (Lift) w J := by
  let := D.topology
  have := D.isTopologicalGroup
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  let : MeasurableSpace ((W) w) := borel _
  have : BorelSpace ((W) w) := ⟨rfl⟩
  rintro ν hν ⟨_,z,hz',he⟩
  by_contra hn
  have hf : C.HasFiniteEllipticTypes w hδ {J} := by
    refine ⟨?_,?_⟩
    · rintro _ rfl
      exact hj
    · intro S μ hμ
      exact (Set.finite_singleton J).image _
  obtain ⟨V',_,_,τ',hc,hi,hsq⟩ := hd
  obtain ⟨i⟩ := hc.nonempty_equiv (e w) ht.1 hi ht.2.2.2.2.1
  obtain ⟨t,hf',hne,hzero⟩ := hf.avoiding C w hδ e R hu (by rintro _ rfl; exact ⟨hz,hn⟩)
    D ρ τ ht ((isEssentiallySquareIntegrable_iff_of_equiv i).mp hsq) ν
  exact mul_ne_zero hz' hne ((he t hf').symm.trans (hzero J rfl))

/-- For some fixed target at `w`, either a member missing just `w` has
proportional traces there, or a single test at `w` detects the target and
a sequence with a constant match pattern missing `b`. The two cases require
nonellipticity at `w` and at `b`, respectively. -/
def HasNonellipticAlternative (Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ)
    (a b w : P) (𝓑 : Set A) : Prop :=
  ∃ (S : ∀ v : P, LocalSplitData (projection ((Tw) v)))
    (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
    (U : Type) (_ : AddCommGroup U) (_ : Module ℂ U)
    (ρ : Representation ℂ ((W) w) V) (τ : Representation ℂ ((G) w) U)
    (ht : C.IsFixedCentreTarget w e R (S w) Ω ρ τ),
    letI : ∀ v : P, TopologicalSpace ((W) v) := fun v => (S v).topology
    letI : ∀ v : P, MeasurableSpace ((W) v) := fun _ => borel _
    haveI : ∀ v : P, IsTopologicalGroup ((W) v) := fun v => (S v).isTopologicalGroup
    haveI : ∀ v : P, T2Space ((W) v) := fun v => (S v).t2Space
    haveI : ∀ v : P, LocallyCompactSpace ((W) v) := fun v => (S v).locallyCompactSpace
    haveI : ∀ v : P, TotallyDisconnectedSpace ((W) v) := fun v => (S v).totallyDisconnectedSpace
    haveI : ∀ v : P, BorelSpace ((W) v) := fun _ => ⟨rfl⟩
    ∃ (ν : ∀ v : P, Measure ((W) v)) (hν : ∀ v, (ν v).IsHaarMeasure),
    haveI : ∀ v, (ν v).IsHaarMeasure := hν
    let ψ := Character.distribution (ν w) ρ ht.2.2.2.2.2.choose
    let φ (v : P) := kpIsotypicCharacter (ν v) hδ ((ι) v)
    let L := kpEllipticPowerLocus ((Tw) w)
    (∃ J ∈ 𝓑, b ≠ w ∧ C.HasExactExceptions hδ Ω e R {w} J ∧ (Ell) b J ∧ ¬ (Ell) w J ∧
      HasKPTraceRay L ψ (φ w J)) ∨
    ∃ (Y : Finset P) (t : SchwartzBruhat ((W) w)), a ∉ Y ∧ Function.support t ⊆ L ∧ ψ t ≠ 0 ∧
      HasKPTypeSequence Y w (fun J v => (Lift) v J) (fun v J J' => φ v J = φ v J')
        (fun J => J ∈ 𝓑 ∧ C.IsWeakLiftWithEllipticValues hδ e R Ω a {w} J ∧
          ¬ (Ell) b J ∧ ¬ (Lift) b J ∧ φ w J t ≠ 0)

variable (𝓑 : Set (Submodule ℂ (Lp ℂ 2 δ))) (hB : ∀ J ∈ 𝓑, IsIrreducibleSubrepresentation (kpL2RightAction δ hδ) J)
  (ho : 𝓑.Pairwise (fun X Y => X ⟂ Y)) (hd : (sSup 𝓑).topologicalClosure = discretePart (kpL2RightAction δ hδ))

omit [CompactSpace (AdeleQuotient K)] in
include hB ho hd in
/-- Restrict any complete orthogonal family to the fixed sector. -/
theorem exists_sectorExpansion_subset (Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ) :
    ∃ X ⊆ 𝓑, IsKPSectorExpansion hδ C.ε.val Ω X := by
  let X := {J ∈ 𝓑 | IsKPDiscreteAutomorphicRepresentation δ hδ C.ε.val J ∧ HasKPCentralAction δ hδ Ω J}
  have hXB : X ⊆ 𝓑 := fun _ h => h.1
  refine ⟨X,hXB,fun J hJ => hJ.2,ho.mono hXB,?_⟩
  intro T ht hr hg hz
  have hs := hasSum_kpDiscreteTraceWeight hB ho hd ht hr
  have hs' : HasSum (fun i : X => kpDiscreteTraceWeight 𝓑 T i.val) (operatorTrace T) := by
    refine (Subtype.val_injective.hasSum_iff ?_).mpr hs
    intro J hx
    by_contra hn
    obtain ⟨hb,hg'⟩ := kpDiscreteTraceWeight_support hB hg hn
    exact hx ⟨⟨J,hb,hg',kpDiscreteTraceWeight_central hz hg' hn⟩,rfl⟩
  apply hs'.congr_fun
  intro i
  let : CompleteSpace i.val := (hB _ (hXB i.property)).1.completeSpace_coe
  rw [kpDiscreteTraceWeight_eq hB T (hXB i.property),
    kpDiscreteTraceWeight_eq (fun J hx => hB J (hXB hx)) T i.property]

/-- In a complete family the bound on competitors gives global uniqueness
as soon as the family contains one full lift. -/
theorem HasAtMostOneCompetitor.uniqueFiniteLift {a b : P}
    (ha : HasKPAuxiliaryDiscreteSeries a (e a) R) (hb : HasKPAuxiliaryDiscreteSeries b (e b) R)
    (hm : C.HasAtMostOneCompetitor e R hδ Ω a b 𝓑)
    {J : A} (hj : J ∈ 𝓑) (hl : C.HasExactExceptions hδ Ω e R ∅ J)
    (hir : ∀ X ∈ 𝓑, IsIrreducibleSubrepresentation (kpL2RightAction δ hδ) X)
    (hor : 𝓑.Pairwise (fun X Y => X ⟂ Y)) (hcl : (sSup 𝓑).topologicalClosure = discretePart (kpL2RightAction δ hδ)) :
    C.HasUniqueFiniteLift hδ e R Ω a b := by
  refine HasLiftIsolation.uniqueFiniteLift C hδ Ω e R a b 𝓑 hir hor hcl ?_ hj hl
  intro X hx hlx Y hy hwy hya hyb
  have lift (v : P) : (Lift) v X := hlx.2.2.1 ⟨v,Finset.notMem_empty _⟩
  exact congrArg Subtype.val (hm ⟨Y,hy⟩ ⟨X,hx⟩ hwy ⟨hlx.1,hlx.2.1,Eventually.of_forall lift⟩
    hya (C.elliptic_of_auxiliary_lift a hδ e R ha (lift a)) hyb (C.elliptic_of_auxiliary_lift b hδ e R hb (lift b)))

theorem HasAtMostOneCompetitor.mono {a b : P} (hm : C.HasAtMostOneCompetitor e R hδ Ω a b 𝓑)
    {X : Set A} (hx : X ⊆ 𝓑) : C.HasAtMostOneCompetitor e R hδ Ω a b X := by
  intro i j hi hj hia hja hib hjb
  exact Subtype.ext (congrArg (fun k : 𝓑 => k.val) (hm ⟨i.val,hx i.property⟩ ⟨j.val,hx j.property⟩ hi hj hia hja hib hjb))

variable [IsFiniteMeasure δ]
include hB ho hd in
/-- With matched powers and finite local targets, failure of the global
conclusion under the competitor bound forces a nonelliptic alternative
for every other discrete series test place, including `b` itself. -/
theorem HasAtMostOneCompetitor.nonelliptic (hr : 0 < r)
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
    (hm : C.HasAtMostOneCompetitor e R hδ Ω a b 𝓑) (hn : ¬ C.HasUniqueFiniteLift hδ e R Ω a b)
    (w : P) (haw : w ≠ a) (hw : HasKPAuxiliaryDiscreteSeries w (e w) R) :
    C.HasNonellipticAlternative e R hδ Ω a b w 𝓑 := by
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
  obtain ⟨Z,hZ⟩ := (HasSectorOrbitalProducts.ray_or_sequence C e R S ρ π₀ ht hδ π h hX
    hΩ.2.2.1 a b w haw ha hw (hm.mono C e R hδ 𝓑 hXB) ν hπ hρ hp).exists
  refine ⟨S,E w,gE w,mE w,V w,gV w,mV w,ρ w,π₀ w,ht w,ν,hν,?_⟩
  rcases hZ with ⟨i,hi,hiB,hout,hray⟩ | ⟨t,ht',hnt,f,hf,hsame,hpair⟩
  · left
    rw [← ad i w] at hray
    have hni : ¬ (Lift) w i.val := by
      intro hw'
      have hf : C.HasExactExceptions hδ Ω e R ∅ i.val := by
        refine ⟨hi.1.1.1,hi.1.1.2.1,?_,fun v hv => (Finset.notMem_empty v hv).elim⟩
        rintro ⟨v,_⟩
        by_cases hv : v = w
        · exact hv.symm ▸ hw'
        · exact hout v hv
      exact hn (hm.uniqueFiniteLift C e R hδ 𝓑 ha hb (hXB i.property) hf hB ho hd)
    have hne' : ¬ (Ell) w i.val := fun hi' => hni (C.lift_of_elliptic_ray e R hδ w hΩ.2.2.1 hw
      hi.1.1.2.1 hi' (S w) (ρ w) (π₀ w) (ht w) (ν w) hray)
    refine ⟨i.val,hXB i.property,fun he => hne' (he ▸ hiB),?_,hiB,hne',hray⟩
    refine ⟨hi.1.1.1,hi.1.1.2.1,?_,?_⟩
    · rintro ⟨v,hv⟩
      exact hout v (fun he => hv (Finset.mem_singleton.mpr he))
    · intro v hv
      obtain rfl := Finset.mem_singleton.mp hv
      exact ⟨hni,hi.2 v (Finset.mem_singleton_self _)⟩
  · right
    refine ⟨Z.erase a,t,Finset.notMem_erase _ _,ht',hnt,fun k => (f k).val,?_,hsame,?_⟩
    · intro k
      obtain ⟨⟨hi,hb',htk⟩,hout⟩ := hf k
      exact ⟨⟨hXB (f k).property,hi,hb',fun hm' => hb' (C.elliptic_of_auxiliary_lift b hδ e R hb hm'),
        (congrArg (fun ξ : Distribution ((W) w) => ξ t) (ad (f k) w)).trans_ne htk⟩,hout⟩
    · intro v hv hv' i j hij heq
      apply hpair v hv hv' hij
      apply CharacterSeparation.nonempty_equiv_of_distribution_eq (ν v) (hπ (f i) v) (hπ (f j) v)
        (h (f i) v).2.1 (h (f j) v).2.1
      exact (ad (f i) v).symm.trans (heq.trans (ad (f j) v))

end Langlands.KazhdanPatterson.KPTraceCoverData

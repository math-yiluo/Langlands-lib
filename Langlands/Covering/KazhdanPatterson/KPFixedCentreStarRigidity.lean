import Langlands.Covering.KazhdanPatterson.KPFixedCentreStarBound
import Langlands.Covering.KazhdanPatterson.KPFixedCentreOrbitalSelection

/-! # From lifting on listed types to lifting at all finite places -/
set_option Elab.async false
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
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
  (S : ∀ v : Global.FinitePlace K, LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ)))
  {E E₀ : Global.FinitePlace K → Type} [∀ v, AddCommGroup (E v)] [∀ v, Module ℂ (E v)]
  [∀ v, AddCommGroup (E₀ v)] [∀ v, Module ℂ (E₀ v)]
  (ρ : ∀ v, Representation ℂ (kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ).Extension (E v))
  (π₀ : ∀ v, Representation ℂ (GeneralLinear (r+1) (HeightOneSpectrum.adicAbv K v).Completion) (E₀ v))
  (ht : ∀ v, C.IsFixedCentreTarget v e R (S v) Ω (ρ v) (π₀ v))
variable {δ : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
  (hδ : IsKPQuotientRightInvariant C.datum C.rationalLift δ)
  {X : Set (Submodule ℂ (Lp ℂ 2 δ))}
  {U : X → Global.FinitePlace K → Type} [∀ j v, AddCommGroup (U j v)] [∀ j v, Module ℂ (U j v)]
  (π : ∀ j v, Representation ℂ (kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ).Extension (U j v))
  (h : ∀ j v, C.IsSectorModel v (S v) Ω hδ j.val (π j v))

/-- For every collection of finite lists, a weak lift matching at `a`
with a nonzero star value at `b` lifts on the listed types away from `b`. -/
def HasListedWeakLifts (Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ) (a b : P) : Prop :=
  ∀ L : P → Finset X, ∃ i : X, C.IsWeakLiftWithEllipticValues hδ e R Ω a {b} i.val ∧
    C.LiftsOnListedTypes e R hδ π b L i

include ht h in
/-- Obtain the weak lifts from one sufficiently large finite set of places.
The deleted place `a` lies outside the exceptional set. -/
theorem HasSectorOrbitalProducts.listed (hX : IsKPSectorExpansion hδ C.ε.val Ω X)
    (hu : ∀ z, ‖(Ω z : ℂ)‖ = 1) (a b : P) (hb : b ≠ a)
    (haux : HasKPAuxiliaryDiscreteSeries b (e b) R) :
    letI : ∀ v : P, TopologicalSpace ((W) v) := fun v => (S v).topology
    letI : ∀ v : P, MeasurableSpace ((W) v) := fun _ => borel _
    haveI : ∀ v : P, IsTopologicalGroup ((W) v) := fun v => (S v).isTopologicalGroup
    haveI : ∀ v : P, T2Space ((W) v) := fun v => (S v).t2Space
    haveI : ∀ v : P, LocallyCompactSpace ((W) v) := fun v => (S v).locallyCompactSpace
    haveI : ∀ v : P, TotallyDisconnectedSpace ((W) v) := fun v => (S v).totallyDisconnectedSpace
    haveI : ∀ v : P, BorelSpace ((W) v) := fun _ => ⟨rfl⟩
    ∀ (ν : ∀ v : P, Measure ((W) v)) [∀ v, (ν v).IsHaarMeasure]
      (hπ : ∀ j v, IsAdmissible (π j v)) (hρ : ∀ v, IsAdmissible (ρ v)),
    C.HasSectorOrbitalProducts hδ e R a S ρ π ν hπ hρ →
    C.HasListedWeakLifts e R hδ π Ω a b := by
  let : ∀ v : P, TopologicalSpace ((W) v) := fun v => (S v).topology
  let : ∀ v : P, MeasurableSpace ((W) v) := fun _ => borel _
  have : ∀ v : P, IsTopologicalGroup ((W) v) := fun v => (S v).isTopologicalGroup
  have : ∀ v : P, T2Space ((W) v) := fun v => (S v).t2Space
  have : ∀ v : P, LocallyCompactSpace ((W) v) := fun v => (S v).locallyCompactSpace
  have : ∀ v : P, TotallyDisconnectedSpace ((W) v) := fun v => (S v).totallyDisconnectedSpace
  have : ∀ v : P, BorelSpace ((W) v) := fun _ => ⟨rfl⟩
  intro ν hν hπ hρ hp
  obtain ⟨Z,_,_,_,_,_,star,avoid,_⟩ :=
    (HasSectorOrbitalProducts.eventually_selection C e R S ρ π₀ ht hδ π h hX hu a b hb haux ν hπ hρ hp).exists
  intro L
  obtain ⟨i,hi,hl⟩ := avoid L
  obtain ⟨hd,hz⟩ := hX.1 _ i.property
  refine ⟨i,⟨⟨⟨hd,hz,LiftsOutside.eventually C e R hδ hi.1⟩,?_⟩,?_⟩,hl⟩
  · intro v hv
    obtain rfl := Finset.mem_singleton.mp hv
    exact hi.1 ⟨v,by simp [Ne.symm hb]⟩
  · intro v hv
    exact (Finset.mem_singleton.mp hv).symm ▸ star i hi

local notation "Ell" => fun w => IsKPFinitePlaceEllipticComponent hζ w c C.hc C.ρ C.hJ C.s C.hs
  C.ε.val C.ε.property

/-- Listing the prescribed index everywhere forces lifting off the test
place if the orthogonality bound identifies it with the selected index. -/
theorem HasListedWeakLifts.outside {a b : P} (hX : IsKPSectorExpansion hδ C.ε.val Ω X)
    (hb : C.HasStarMultiplicityBound hδ e R Ω a b) (hl : C.HasListedWeakLifts e R hδ π Ω a b)
    (i : X) (hi : C.IsWeakFixedCentreLift e R hδ Ω i.val) (he : (Ell) a δ hδ i.val)
    (hs : C.HasEllipticStarComponent b Ω hδ i.val) : C.LiftsOutside e R hδ {b} i.val := by
  obtain ⟨j,hj,hm⟩ := hl (fun _ => {i})
  have hji := HasStarMultiplicityBound.eq C hδ e R hb hX j i hj hi he hs
  subst j
  exact LiftsOnListedTypes.outside C e R hδ π hm fun _ _ => Finset.mem_singleton_self _

/-- Use `b` first to match at `w`. The resulting elliptic component at
`w` allows the second bound to give matching also at `b`. -/
theorem HasListedWeakLifts.full {a b w : P} (hX : IsKPSectorExpansion hδ C.ε.val Ω X)
    (hu : ∀ z, ‖(Ω z : ℂ)‖ = 1) (hw : w ≠ b)
    (ha : HasKPAuxiliaryDiscreteSeries a (e a) R) (hd : HasKPAuxiliaryDiscreteSeries w (e w) R)
    (hb : C.HasStarMultiplicityBound hδ e R Ω a b) (hw' : C.HasStarMultiplicityBound hδ e R Ω a w)
    (lb : C.HasListedWeakLifts e R hδ π Ω a b) (lw : C.HasListedWeakLifts e R hδ π Ω a w) :
    ∃ i : X, C.IsWeakLiftWithEllipticValues hδ e R Ω a {b} i.val ∧
      ∀ v, IsKPFinitePlaceGlobalLift hζ v c C.hc C.ρ C.hJ C.s C.hs C.ε.val C.ε.property e δ hδ R i.val := by
  obtain ⟨i,hi,_⟩ := lb fun _ => ∅
  have he := C.elliptic_of_auxiliary_lift a hδ e R ha (hi.1.2 a (Finset.mem_singleton_self _))
  have ho := HasListedWeakLifts.outside C e R hδ π hX hb lb i hi.1.1 he (hi.2 b (Finset.mem_singleton_self _))
  refine ⟨i,hi,fun v => ?_⟩
  by_cases hv : v = b
  · subst v
    have hew := C.elliptic_of_auxiliary_lift w hδ e R hd (ho ⟨w,by simp [hw]⟩)
    have hs := C.star_of_elliptic w hδ hu hi.1.1.1 hi.1.1.2.1 hew
    exact HasListedWeakLifts.outside C e R hδ π hX hw' lw i hi.1.1 he hs ⟨b,by simp [Ne.symm hw]⟩
  exact ho ⟨v,by simp [hv]⟩

end Langlands.KazhdanPatterson.KPTraceCoverData

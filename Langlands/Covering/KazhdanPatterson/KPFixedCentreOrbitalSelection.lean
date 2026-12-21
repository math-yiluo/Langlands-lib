import Langlands.Covering.KazhdanPatterson.KPFixedCentreSectorTests
import Langlands.Covering.KazhdanPatterson.KPFixedCentreOrbitalArch

/-! # Selecting lifts with one elliptic test fixed -/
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

/-- Keep the same detecting elliptic test and coefficients while excluding
arbitrary finite lists of incorrect types. Finite slices on contributing
indices suffice for lifting at every place other than `b`. -/
def HasOrbitalSelection (Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ)
    (b : P) (Y : Finset P) :
    letI : ∀ v : P, TopologicalSpace ((W) v) := fun v => (S v).topology
    letI : ∀ v : P, MeasurableSpace ((W) v) := fun _ => borel _
    haveI : ∀ v : P, IsTopologicalGroup ((W) v) := fun v => (S v).isTopologicalGroup
    haveI : ∀ v : P, T2Space ((W) v) := fun v => (S v).t2Space
    haveI : ∀ v : P, LocallyCompactSpace ((W) v) := fun v => (S v).locallyCompactSpace
    haveI : ∀ v : P, TotallyDisconnectedSpace ((W) v) := fun v => (S v).totallyDisconnectedSpace
    haveI : ∀ v : P, BorelSpace ((W) v) := fun _ => ⟨rfl⟩
    ∀ (ν : ∀ v : P, Measure ((W) v)) [∀ v, (ν v).IsHaarMeasure]
      (_ : ∀ j v, IsAdmissible (π j v)) (_ : ∀ v, IsAdmissible (ρ v)), Prop := by
  let : ∀ v : P, TopologicalSpace ((W) v) := fun v => (S v).topology
  let : ∀ v : P, MeasurableSpace ((W) v) := fun _ => borel _
  have : ∀ v : P, IsTopologicalGroup ((W) v) := fun v => (S v).isTopologicalGroup
  have : ∀ v : P, T2Space ((W) v) := fun v => (S v).t2Space
  have : ∀ v : P, LocallyCompactSpace ((W) v) := fun v => (S v).locallyCompactSpace
  have : ∀ v : P, TotallyDisconnectedSpace ((W) v) := fun v => (S v).totallyDisconnectedSpace
  have : ∀ v : P, BorelSpace ((W) v) := fun _ => ⟨rfl⟩
  intro ν hν hπ hρ
  let A (i : X) := C.LiftsOutside e R hδ (insert b Y) i.val
  exact ∃ (d : X → ℂ) (g : SchwartzBruhat ((W) b)),
    Function.support g ⊆ kpEllipticPowerLocus ((Tw) b) ∧
    Character.distribution (ν b) (ρ b) (hρ b) g ≠ 0 ∧
    (∀ f : ∀ v : Y, SchwartzBruhat ((W) v.val),
      (∀ v, Function.support (f v) ⊆ kpRegularPowerLocus ((Tw) v.val)) →
      HasKPWeightedTraceProduct (Y := insert b Y) ν ρ hρ π hπ A d (kpInsertTest (H := W) (Y := Y) (w := b) f g)) ∧
    let B (i : X) := A i ∧ d i ≠ 0 ∧ Character.distribution (ν b) (π i b) (hπ i b) g ≠ 0
    (∀ i, B i → C.HasEllipticStarComponent b Ω hδ i.val) ∧
    (∀ L : P → Finset X, ∃ i, B i ∧ C.LiftsOnListedTypes e R hδ π b L i) ∧
    (HasKPFiniteTypeSlices ν ρ hρ π hπ (fun v => kpRegularPowerLocus ((Tw) v)) B Y →
      ∃ i, B i ∧ C.LiftsOutside e R hδ {b} i.val)

include ht h in
/-- The orbital products on an enlarged set yield type selection on the
remaining places when the additional place is auxiliary discrete series. -/
theorem HasOrbitalProducts.selection (hX : IsKPSectorExpansion hδ C.ε.val Ω X)
    (hu : ∀ z, ‖(Ω z : ℂ)‖ = 1) (b : P) (Y : Finset P) (hb : b ∉ Y)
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
    C.HasOrbitalProducts (insert b Y) S ρ π
      (fun i : X => C.LiftsOutside e R hδ (insert b Y) i.val) ν hπ hρ →
    C.HasOrbitalSelection e R S ρ hδ π Ω b Y ν hπ hρ := by
  let : ∀ v : P, TopologicalSpace ((W) v) := fun v => (S v).topology
  let : ∀ v : P, MeasurableSpace ((W) v) := fun _ => borel _
  have : ∀ v : P, IsTopologicalGroup ((W) v) := fun v => (S v).isTopologicalGroup
  have : ∀ v : P, T2Space ((W) v) := fun v => (S v).t2Space
  have : ∀ v : P, LocallyCompactSpace ((W) v) := fun v => (S v).locallyCompactSpace
  have : ∀ v : P, TotallyDisconnectedSpace ((W) v) := fun v => (S v).totallyDisconnectedSpace
  have : ∀ v : P, BorelSpace ((W) v) := fun _ => ⟨rfl⟩
  intro ν hν hπ hρ hp
  obtain ⟨d,hd⟩ := hp
  obtain ⟨g,hg,hn⟩ := C.exists_detectingEllipticPower b e R S ρ π₀ ht hu haux (ν b) (hρ b)
  let A (i : X) := C.LiftsOutside e R hδ (insert b Y) i.val
  let B (i : X) := A i ∧ d i ≠ 0 ∧ Character.distribution (ν b) (π i b) (hπ i b) g ≠ 0
  let T (v : P) := kpRegularPowerLocus ((Tw) v)
  have prod (f : ∀ v : Y, SchwartzBruhat ((W) v.val)) (hf : ∀ v : Y, Function.support (f v) ⊆ T v.val) :
      HasKPWeightedTraceProduct (Y := insert b Y) ν ρ hρ π hπ A d (kpInsertTest (H := W) (Y := Y) (w := b) f g) := by
    have hr : Function.support g ⊆ T b := fun _ hx => ⟨(hg hx).1.1,(hg hx).2⟩
    apply hd (kpInsertTest (H := W) (Y := Y) (w := b) f g)
      (kpInsertTest.support (H := W) (Y := Y) (w := b) (R := T) f g hf hr)
    refine ⟨⟨b, Finset.mem_insert_self _ _⟩, ?_⟩
    rw [kpInsertTest.at_new (H := W) (Y := Y) (w := b) f g]
    exact hg
  have hit (f : ∀ v : Y, SchwartzBruhat ((W) v.val))
      (hf : ∀ v : Y, Function.support (f v) ⊆ T v.val ∧
        Character.distribution (ν v.val) (ρ v.val) (hρ v.val) (f v) ≠ 0) :
      ∃ i : X, B i ∧ ∀ v : Y, Character.distribution (ν v.val) (π i v.val) (hπ i v.val) (f v) ≠ 0 := by
    exact HasKPWeightedTraceProduct.detect_insert (I := X) (Q := P) («G» := W) (A := A)
      (U := U) (E := E) (Y := Y) (b := b) (μ := ν) (ρ := ρ) (π := π)
      (hπ := hπ) (hρ := hρ) (d := d) (g := g) hb hn f (prod f fun v => (hf v).1) (fun v => (hf v).2)
  have htst := C.sector_type_tests e R S ρ π₀ ht hδ π h ν hπ hρ
  refine ⟨d,g,hg,hn,prod,?_,?_,?_⟩
  · intro i hi
    exact C.sector_elliptic_value S hδ π h i b (ν b) g hg hi.2.2
  · intro L
    obtain ⟨i,hi,he⟩ := htst.avoid (Y := Y) (A := B) hit (fun v => L v.val)
    exact ⟨i,hi,C.liftsOnListedTypes_of_equiv (b := b) (Y := Y) e R S ρ π₀ ht hδ π h L i
      (hX.1 _ i.property).2 hi.1 he⟩
  · intro hs
    obtain ⟨i,hi,he⟩ := htst.select (Y := Y) (A := B) hs hit
    have hl := C.liftsOnListedTypes_of_equiv (b := b) (Y := Y) e R S ρ π₀ ht hδ π h (fun _ => {i}) i
      (hX.1 _ i.property).2 hi.1 (fun v _ => he v)
    exact ⟨i,hi,LiftsOnListedTypes.outside C e R hδ π hl fun _ _ => Finset.mem_singleton_self _⟩

include ht h in
/-- For a fixed supercuspidal place `a` and a different auxiliary place
`b`, selection holds after deleting both from any sufficiently large set. -/
theorem HasSectorOrbitalProducts.eventually_selection (hX : IsKPSectorExpansion hδ C.ε.val Ω X)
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
    ∀ᶠ Z : Finset P in atTop,
      C.HasOrbitalSelection e R S ρ hδ π Ω b ((Z.erase a).erase b) ν hπ hρ := by
  let : ∀ v : P, TopologicalSpace ((W) v) := fun v => (S v).topology
  let : ∀ v : P, MeasurableSpace ((W) v) := fun _ => borel _
  have : ∀ v : P, IsTopologicalGroup ((W) v) := fun v => (S v).isTopologicalGroup
  have : ∀ v : P, T2Space ((W) v) := fun v => (S v).t2Space
  have : ∀ v : P, LocallyCompactSpace ((W) v) := fun v => (S v).locallyCompactSpace
  have : ∀ v : P, TotallyDisconnectedSpace ((W) v) := fun v => (S v).totallyDisconnectedSpace
  have : ∀ v : P, BorelSpace ((W) v) := fun _ => ⟨rfl⟩
  intro ν hν hπ hρ hp
  filter_upwards [eventually_ge_atTop ({b} : Finset P), hp] with Z hZ hprod
  have hmem : b ∈ Z.erase a := Finset.mem_erase.mpr ⟨hb, hZ (Finset.mem_singleton_self _)⟩
  apply HasOrbitalProducts.selection C e R S ρ π₀ ht hδ π h hX hu b ((Z.erase a).erase b)
    (Finset.notMem_erase _ _) haux ν hπ hρ
  rw [Finset.insert_erase hmem]
  exact hprod

end Langlands.KazhdanPatterson.KPTraceCoverData

import Langlands.Covering.KazhdanPatterson.KPFixedCentreStarGlobal
import Langlands.Covering.KazhdanPatterson.KPFixedCentreTypeSequence

/-! # Proportional elliptic traces or distinct exceptional types in a sector -/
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

local notation "Ell" => fun v : P => IsKPFinitePlaceEllipticComponent hζ v c C.hc C.ρ C.hJ C.s C.hs
  C.ε.val C.ε.property δ hδ
local notation "Lift" => fun v : P => IsKPFinitePlaceGlobalLift hζ v c C.hc C.ρ C.hJ C.s C.hs
  C.ε.val C.ε.property e δ hδ R

include ht h in
/-- Keep any detecting elliptic power test fixed and exclude finitely
many incorrect types at all the other free places. -/
theorem HasOrbitalProducts.at_test (hX : IsKPSectorExpansion hδ C.ε.val Ω X)
    (b : P) (Y : Finset P) (hb : b ∉ Y) :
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
    ∀ g : SchwartzBruhat ((W) b), Function.support g ⊆ kpEllipticPowerLocus ((Tw) b) →
      Character.distribution (ν b) (ρ b) (hρ b) g ≠ 0 → ∀ s : Finset X,
      ∃ i : X, C.LiftsOutside e R hδ (insert b Y) i.val ∧ C.HasEllipticStarComponent b Ω hδ i.val ∧
        Character.distribution (ν b) (π i b) (hπ i b) g ≠ 0 ∧
        C.LiftsOnListedTypes e R hδ π b (fun _ => s) i := by
  let : ∀ v : P, TopologicalSpace ((W) v) := fun v => (S v).topology
  let : ∀ v : P, MeasurableSpace ((W) v) := fun _ => borel _
  have : ∀ v : P, IsTopologicalGroup ((W) v) := fun v => (S v).isTopologicalGroup
  have : ∀ v : P, T2Space ((W) v) := fun v => (S v).t2Space
  have : ∀ v : P, LocallyCompactSpace ((W) v) := fun v => (S v).locallyCompactSpace
  have : ∀ v : P, TotallyDisconnectedSpace ((W) v) := fun v => (S v).totallyDisconnectedSpace
  have : ∀ v : P, BorelSpace ((W) v) := fun _ => ⟨rfl⟩
  intro ν hν hπ hρ hp
  obtain ⟨d,hd⟩ := hp
  intro g hg hn s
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
  obtain ⟨i,hi,he⟩ := htst.avoid (Y := Y) (A := B) hit (fun _ => s)
  exact ⟨i,hi.1,C.sector_elliptic_value S hδ π h i b (ν b) g hg hi.2.2,hi.2.2,
    C.liftsOnListedTypes_of_equiv (b := b) (Y := Y) e R S ρ π₀ ht hδ π h (fun _ => s) i
      (hX.1 _ i.property).2 hi.1 he⟩

/-- At most one member of the family is a weak lift elliptic at both
specified places. This condition does not require existence. -/
def HasAtMostOneCompetitor (Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ)
    (a b : P) (X : Set (Submodule ℂ (Lp ℂ 2 δ))) : Prop :=
  ∀ i j : X, C.IsWeakFixedCentreLift e R hδ Ω i.val → C.IsWeakFixedCentreLift e R hδ Ω j.val →
    (Ell) a i.val → (Ell) a j.val → (Ell) b i.val → (Ell) b j.val → i = j

include ht h in
/-- At an auxiliary place `w` different from `a`, either one member
matches off `w` and has proportional trace on elliptic powers there,
or one test at `w` detects a sequence of members nonelliptic at `b`
with distinct types at each mismatch away from `w`. -/
theorem HasSectorOrbitalProducts.ray_or_sequence (hX : IsKPSectorExpansion hδ C.ε.val Ω X)
    (hu : ∀ z, ‖(Ω z : ℂ)‖ = 1) (a b w : P) (hw : w ≠ a)
    (ha : HasKPAuxiliaryDiscreteSeries a (e a) R) (hd : HasKPAuxiliaryDiscreteSeries w (e w) R)
    (hm : C.HasAtMostOneCompetitor e R hδ Ω a b X) :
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
      (∃ i : X, C.IsWeakLiftWithEllipticValues hδ e R Ω a {w} i.val ∧ (Ell) b i.val ∧
        (∀ v, v ≠ w → (Lift) v i.val) ∧ HasKPTraceRay (kpEllipticPowerLocus ((Tw) w))
          (Character.distribution (ν w) (ρ w) (hρ w)) (Character.distribution (ν w) (π i w) (hπ i w))) ∨
      ∃ t : SchwartzBruhat ((W) w), Function.support t ⊆ kpEllipticPowerLocus ((Tw) w) ∧
        Character.distribution (ν w) (ρ w) (hρ w) t ≠ 0 ∧
        HasKPTypeSequence (Z.erase a) w (fun i : X => fun v => (Lift) v i.val)
          (fun v i j => Nonempty ((π i v).Equiv (π j v)))
          (fun i => C.IsWeakLiftWithEllipticValues hδ e R Ω a {w} i.val ∧ ¬ (Ell) b i.val ∧
            Character.distribution (ν w) (π i w) (hπ i w) t ≠ 0) := by
  let : ∀ v : P, TopologicalSpace ((W) v) := fun v => (S v).topology
  let : ∀ v : P, MeasurableSpace ((W) v) := fun _ => borel _
  have : ∀ v : P, IsTopologicalGroup ((W) v) := fun v => (S v).isTopologicalGroup
  have : ∀ v : P, T2Space ((W) v) := fun v => (S v).t2Space
  have : ∀ v : P, LocallyCompactSpace ((W) v) := fun v => (S v).locallyCompactSpace
  have : ∀ v : P, TotallyDisconnectedSpace ((W) v) := fun v => (S v).totallyDisconnectedSpace
  have : ∀ v : P, BorelSpace ((W) v) := fun _ => ⟨rfl⟩
  intro ν hν hπ hρ hp
  filter_upwards [eventually_ge_atTop ({w} : Finset P), hp] with Z hZ hprod
  have hwZ : w ∈ Z.erase a := Finset.mem_erase.mpr ⟨hw,hZ (Finset.mem_singleton_self _)⟩
  apply kpTraceRay_or_typeSequence (fun i : X => Character.distribution (ν w) (π i w) (hπ i w))
    (fun _ _ _ h' => h'.map fun u => u.symm) (fun _ _ => ⟨Representation.Equiv.refl _⟩)
  · intro i j hi hj hbi hbj
    exact hm i j hi.1.1 hj.1.1 (C.elliptic_of_auxiliary_lift a hδ e R ha
      (hi.1.2 a (Finset.mem_singleton_self _))) (C.elliptic_of_auxiliary_lift a hδ e R ha
        (hj.1.2 a (Finset.mem_singleton_self _))) hbi hbj
  · exact C.exists_detectingEllipticPower w e R S ρ π₀ ht hu hd (ν w) (hρ w)
  intro t ht' hn s
  have sel := HasOrbitalProducts.at_test C e R S ρ π₀ ht hδ π h hX w ((Z.erase a).erase w)
    (Finset.notMem_erase _ _) ν hπ hρ
  rw [Finset.insert_erase hwZ] at sel
  obtain ⟨i,hi,hs,hne,hl⟩ := sel hprod t ht' hn s
  obtain ⟨hi',hz⟩ := hX.1 _ i.property
  refine ⟨i,⟨⟨⟨⟨hi',hz,LiftsOutside.eventually C e R hδ hi⟩,?_⟩,?_⟩,hne,fun v hv => hi ⟨v,hv⟩⟩,hl⟩
  · intro v hv
    obtain rfl := Finset.mem_singleton.mp hv
    exact hi ⟨v,Finset.notMem_erase _ _⟩
  · intro v hv
    exact (Finset.mem_singleton.mp hv).symm ▸ hs

end Langlands.KazhdanPatterson.KPTraceCoverData

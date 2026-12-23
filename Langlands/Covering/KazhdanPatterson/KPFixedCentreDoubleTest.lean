import Langlands.Covering.KazhdanPatterson.KPFixedCentreCrossComparison
import Langlands.Covering.KazhdanPatterson.KPFixedCentreNonelliptic
import Langlands.Representation.Character.WeightedTest

/-! # Simultaneous nonellipticity at two auxiliary places -/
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

open JacquetLanglands
local notation "ι" => fun v : P => kpFinitePlaceTwistedAdelicEmbedding hζ v c C.hc C.ρ C.hJ C.s C.hs

/-- A weak lift matching at `a` and outside the finite set `Y`, nonelliptic at
both `b` and `w`. Listed types away from these two places must lift. A star
value is required at each of the two places where the type is listed and at
least at one of them. -/
def IsDoubleTestWitness (Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ)
    (a b w : P) (Y : Finset P) (s : Finset X) (i : X) : Prop :=
  let L := fun v => ∃ j ∈ s, Nonempty ((π i v).Equiv (π j v))
  C.IsWeakFixedCentreLift e R hδ Ω i.val ∧ (Lift) a i.val ∧ C.LiftsOutside e R hδ Y i.val ∧
    ¬ (Ell) b i.val ∧ ¬ (Ell) w i.val ∧
    (∀ v, v ≠ b → v ≠ w → L v → (Lift) v i.val) ∧
    ((C.HasEllipticStarComponent b Ω hδ i.val ∧ C.HasEllipticStarComponent w Ω hδ i.val) ∨
      (C.HasEllipticStarComponent w Ω hδ i.val ∧ ¬ L b) ∨
      (C.HasEllipticStarComponent b Ω hδ i.val ∧ ¬ L w))

include ht h in
/-- In a central sector with orbital comparisons and at most one competitor
for each pair `a,b` and `a,w`, produce a full lift or simultaneous
nonellipticity subject to an arbitrary finite list of types. -/
theorem HasOrbitalProducts.double_test (hX : IsKPSectorExpansion hδ C.ε.val Ω X)
    (hu : ∀ z, ‖(Ω z : ℂ)‖ = 1) (a : P) (Y : Finset P) (hay : a ∉ Y)
    (b w : Y) (hbw : b ≠ w) (ha : HasKPAuxiliaryDiscreteSeries a (e a) R)
    (hb : HasKPAuxiliaryDiscreteSeries b.val (e b.val) R)
    (hw : HasKPAuxiliaryDiscreteSeries w.val (e w.val) R)
    (hmb : C.HasAtMostOneCompetitor e R hδ Ω a b.val X)
    (hmw : C.HasAtMostOneCompetitor e R hδ Ω a w.val X) :
    letI : ∀ v : P, TopologicalSpace ((W) v) := fun v => (S v).topology
    letI : ∀ v : P, MeasurableSpace ((W) v) := fun _ => borel _
    haveI : ∀ v : P, IsTopologicalGroup ((W) v) := fun v => (S v).isTopologicalGroup
    haveI : ∀ v : P, T2Space ((W) v) := fun v => (S v).t2Space
    haveI : ∀ v : P, LocallyCompactSpace ((W) v) := fun v => (S v).locallyCompactSpace
    haveI : ∀ v : P, TotallyDisconnectedSpace ((W) v) := fun v => (S v).totallyDisconnectedSpace
    haveI : ∀ v : P, BorelSpace ((W) v) := fun _ => ⟨rfl⟩
    ∀ (ν : ∀ v : P, Measure ((W) v)) [∀ v, (ν v).IsHaarMeasure]
      (hπ : ∀ j v, IsAdmissible (π j v)) (hρ : ∀ v, IsAdmissible (ρ v)),
    C.HasOrbitalProducts Y S ρ π (fun i : X => C.LiftsOutside e R hδ Y i.val) ν hπ hρ →
    (∃ i : X, C.HasExactExceptions hδ Ω e R ∅ i.val) ∨
      ∀ s, ∃ i, C.IsDoubleTestWitness e R hδ π Ω a b.val w.val Y s i := by
  let : ∀ v : P, TopologicalSpace ((W) v) := fun v => (S v).topology
  let : ∀ v : P, MeasurableSpace ((W) v) := fun _ => borel _
  have : ∀ v : P, IsTopologicalGroup ((W) v) := fun v => (S v).isTopologicalGroup
  have : ∀ v : P, T2Space ((W) v) := fun v => (S v).t2Space
  have : ∀ v : P, LocallyCompactSpace ((W) v) := fun v => (S v).locallyCompactSpace
  have : ∀ v : P, TotallyDisconnectedSpace ((W) v) := fun v => (S v).totallyDisconnectedSpace
  have : ∀ v : P, BorelSpace ((W) v) := fun _ => ⟨rfl⟩
  intro ν hν hπ hρ hp
  obtain ⟨d,hd⟩ := hp
  let A (i : X) := C.LiftsOutside e R hδ Y i.val
  let B (v : P) : Set X := {i | C.IsWeakFixedCentreLift e R hδ Ω i.val ∧ (Ell) a i.val ∧ (Ell) v i.val}
  have fin (v : P) (hm : C.HasAtMostOneCompetitor e R hδ Ω a v X) : (B v).Finite := by
    apply Set.Subsingleton.finite
    exact fun i hi j hj => hm i j hi.1 hj.1 hi.2.1 hj.2.1 hi.2.2 hj.2.2
  have fb := fin b.val hmb
  have fw := fin w.val hmw
  let T (v : Y) := SchwartzBruhat ((W) v.val)
  let u (v : Y) (x : T v) := Character.distribution (ν v.val) (ρ v.val) (hρ v.val) x
  let t (v : Y) (i : X) (x : T v) := Character.distribution (ν v.val) (π i v.val) (hπ i v.val) x
  let D (v : Y) (x : T v) := Function.support x ⊆ kpRegularPowerLocus ((Tw) v.val)
  let M (v : Y) (i : X) := (Lift) v.val i.val
  have avoid (v : Y) (hv : HasKPAuxiliaryDiscreteSeries v.val (e v.val) R) (hvf : (B v.val).Finite) :
      ∃ x : T v, Function.support x ⊆ kpEllipticPowerLocus ((Tw) v.val) ∧ u v x ≠ 0 ∧
        ∀ i ∈ B v.val, t v i x ≠ 0 → M v i := by
    let J := Subtype.val '' {i ∈ B v.val | ¬ M v i}
    have fj : J.Finite := (hvf.subset fun _ hi => hi.1).image _
    have hj : C.HasFiniteEllipticTypes v.val hδ J := by
      refine ⟨?_,fun _ _ _ => fj.image _⟩
      rintro _ ⟨i,hi,rfl⟩
      exact hi.1.2.2
    obtain ⟨V',_,_,τ',hc,hi,hsq⟩ := hv
    obtain ⟨l⟩ := hc.nonempty_equiv (e v.val) (ht v.val).1 hi (ht v.val).2.2.2.2.1
    obtain ⟨x,hx,hn,hz⟩ := hj.avoiding C v.val hδ e R hu
      (by rintro _ ⟨i,hi,rfl⟩; exact ⟨hi.1.1.2.1,hi.2⟩) (S v.val) (ρ v.val) (π₀ v.val) (ht v.val)
        ((isEssentiallySquareIntegrable_iff_of_equiv l).mp hsq) (ν v.val)
    refine ⟨x,hx,hn,?_⟩
    intro i hi hne
    by_contra hn'
    have he := hz i.val ⟨i,⟨hi,hn'⟩,rfl⟩
    rw [kpIsotypicCharacter_eq (ν v.val) (hπ i v.val) (h i v.val).2.2.1 (h i v.val).2.1] at he
    exact hne he
  obtain ⟨g,hg,hg',hg''⟩ := avoid b hb fb
  obtain ⟨f,hf,hf',hf''⟩ := avoid w hw fw
  have hc : HasKPCrossComparison u t D A d g f := by
    intro x hx he
    apply hd x hx
    rcases he with he | he
    · exact ⟨b,he.symm ▸ hg⟩
    · exact ⟨w,he.symm ▸ hf⟩
  have eqv (v : Y) (i : X) : M v i ↔ Nonempty ((π i v.val).Equiv (ρ v.val)) :=
    C.sector_lift_iff_equiv e R S ρ π₀ ht hδ π h i v.val (hX.1 _ i.property).2
  have he (v : Y) (i : X) (hi : M v i) (x : T v) : t v i x = u v x := by
    obtain ⟨l⟩ := (eqv v i).mp hi
    unfold t u
    rw [Character.distribution_eq_of_equiv _ _ _ l]
  apply or_iff_not_imp_left.mpr
  intro hfull s
  let s' := s ∪ (fb.union fw).toFinset
  let L (v : P) (i : X) := ∃ j ∈ s', Nonempty ((π i v).Equiv (π j v))
  have sub (v : P) (i : X) (hi : ∃ j ∈ s, Nonempty ((π i v).Equiv (π j v))) : L v i := by
    obtain ⟨j,hj,hl⟩ := hi
    exact ⟨j,Finset.mem_union_left _ hj,hl⟩
  have sel (v : Y) : ∃ x, (D v x ∧ u v x ≠ 0) ∧ ∀ i, L v.val i → ¬ M v i → t v i x = 0 := by
    obtain ⟨x,hx,hn,hsel⟩ := C.sector_type_tests e R S ρ π₀ ht hδ π h ν hπ hρ v.val s'
    exact ⟨x,⟨hx,hn⟩,fun i hi hm => Classical.byContradiction fun hne => hm ((eqv v i).mpr (hsel i hi hne))⟩
  obtain ⟨i,hi,_,hv,hcases⟩ := hc.witness hbw ⟨fun _ hx => ⟨(hg hx).1.1,(hg hx).2⟩,hg'⟩
    ⟨fun _ hx => ⟨(hf hx).1.1,(hf hx).2⟩,hf'⟩ M (fun v => L v.val) he sel
  have hm (v : P) (hvb : v ≠ b.val) (hvw : v ≠ w.val) (hl : L v i) : (Lift) v i.val := by
    by_cases hy : v ∈ Y
    · exact hv ⟨v,hy⟩ (fun h' => hvb (congrArg Subtype.val h')) (fun h' => hvw (congrArg Subtype.val h')) hl
    · exact hi ⟨v,hy⟩
  obtain ⟨hi',hz⟩ := hX.1 _ i.property
  have weak : C.IsWeakFixedCentreLift e R hδ Ω i.val := ⟨hi',hz,LiftsOutside.eventually C e R hδ hi⟩
  have hia : (Lift) a i.val := hi ⟨a,hay⟩
  have hia' := C.elliptic_of_auxiliary_lift a hδ e R ha hia
  have mem (hm' : (Ell) b.val i.val ∨ (Ell) w.val i.val) (v : P) : L v i := by
    refine ⟨i,Finset.mem_union_right _ ((fb.union fw).mem_toFinset.mpr ?_),⟨.refl _⟩⟩
    exact hm'.imp (fun h' => ⟨weak,hia',h'⟩) (fun h' => ⟨weak,hia',h'⟩)
  have ne : ¬ ((Ell) b.val i.val ∨ (Ell) w.val i.val) := by
    intro hx
    rcases hcases with ⟨hig,hif,hiff⟩ | ⟨_,hn,_⟩ | ⟨_,hn,_⟩
    · have hmb' : M b i := hx.elim (fun h' => hg'' i ⟨weak,hia',h'⟩ hig)
        (fun h' => hiff.mpr (hf'' i ⟨weak,hia',h'⟩ hif))
      apply hfull
      refine ⟨i,hi',hz,?_,fun v hv' => (Finset.notMem_empty v hv').elim⟩
      rintro ⟨v,_⟩
      by_cases h₁ : v = b.val
      · exact h₁.symm ▸ hmb'
      by_cases h₂ : v = w.val
      · exact h₂.symm ▸ hiff.mp hmb'
      exact hm v h₁ h₂ (mem hx v)
    · exact hn (mem hx _)
    · exact hn (mem hx _)
  refine ⟨i,weak,hia,hi,fun h' => ne (.inl h'),fun h' => ne (.inr h'),
    fun v h₁ h₂ hl => hm v h₁ h₂ (sub v i hl),?_⟩
  have starb := C.sector_elliptic_value S hδ π h i b.val (ν b.val) g hg
  have starw := C.sector_elliptic_value S hδ π h i w.val (ν w.val) f hf
  rcases hcases with ⟨hig,hif,_⟩ | ⟨hif,hn,_⟩ | ⟨hig,hn,_⟩
  · exact .inl ⟨starb hig,starw hif⟩
  · exact .inr (.inl ⟨starw hif,fun hl => hn (sub _ i hl)⟩)
  · exact .inr (.inr ⟨starb hig,fun hl => hn (sub _ i hl)⟩)

end Langlands.KazhdanPatterson.KPTraceCoverData

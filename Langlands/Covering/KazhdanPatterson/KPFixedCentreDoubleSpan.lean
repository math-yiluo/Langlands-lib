import Langlands.Covering.KazhdanPatterson.KPFixedCentreCrossSpan
import Langlands.Covering.KazhdanPatterson.KPFixedCentreNonelliptic
import Langlands.Representation.Character.WeightedTest

/-! # Products of traces of doubly nonelliptic members -/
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

local notation "Space" => Submodule ℂ (Lp ℂ 2 δ)

/-- Weak lifts in the given family outside `Y` which are nonelliptic
at both `b` and `w`. -/
def doubleNonelliptic (Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ)
    (b w : P) (Y : Finset P) (𝓑 : Set Space) : Set Space :=
  {J | J ∈ 𝓑 ∧ C.IsWeakFixedCentreLift e R hδ Ω J ∧ C.LiftsOutside e R hδ Y J ∧
    ¬ (Ell) b J ∧ ¬ (Ell) w J}

/-- Finitely many characters at `v` among members of `B` detected by
one fixed elliptic power test at `u`, for each such test separately. -/
def HasFiniteOppositeTypes (v u : P) (B : Set Space) : Prop :=
  ∀ (Dv : LocalSplitData (projection ((Tw) v))) (Du : LocalSplitData (projection ((Tw) u))),
    letI := Dv.topology
    haveI := Dv.isTopologicalGroup
    haveI := Dv.t2Space
    haveI := Dv.locallyCompactSpace
    haveI := Dv.totallyDisconnectedSpace
    letI : MeasurableSpace ((W) v) := borel _
    haveI : BorelSpace ((W) v) := ⟨rfl⟩
    letI := Du.topology
    haveI := Du.isTopologicalGroup
    haveI := Du.t2Space
    haveI := Du.locallyCompactSpace
    haveI := Du.totallyDisconnectedSpace
    letI : MeasurableSpace ((W) u) := borel _
    haveI : BorelSpace ((W) u) := ⟨rfl⟩
    ∀ (μ : Measure ((W) v)) [μ.IsHaarMeasure] (ν : Measure ((W) u)) [ν.IsHaarMeasure]
      (f : SchwartzBruhat ((W) u)), Function.support f ⊆ kpEllipticPowerLocus ((Tw) u) →
      (kpIsotypicCharacter μ hδ ((ι) v) '' {J ∈ B | kpIsotypicCharacter ν hδ ((ι) u) J f ≠ 0}).Finite

private theorem finite_list {I U : Type} (B : Set I) (p : I → U) (hf : (p '' B).Finite) :
    ∃ L : Finset I, ∀ i ∈ B, ∃ j ∈ L, p i = p j := by
  let : Fintype ↥(p '' B) := hf.fintype
  have rep (y : p '' B) : ∃ j, p j = y.val := by
    obtain ⟨j,_,hj⟩ := y.property
    exact ⟨j,hj⟩
  choose j hj using rep
  refine ⟨Finset.univ.image j,?_⟩
  intro i hi
  let y : p '' B := ⟨p i,i,hi,rfl⟩
  exact ⟨j y,Finset.mem_image.mpr ⟨y,Finset.mem_univ _,rfl⟩,(hj y).symm⟩

include ht h in
/-- With finite opposite types on the doubly nonelliptic family, any
finite sample of pairs on elliptic powers gives a span relation, provided
elliptic competitors match at their own place and no full lift occurs. -/
theorem HasOrbitalProducts.double_span (hX : IsKPSectorExpansion hδ C.ε.val Ω X)
    (𝓑 : Set Space) (hXB : X ⊆ 𝓑) (a : P) (Y : Finset P) (hay : a ∉ Y)
    (b w : Y) (hbw : b ≠ w) (ha : HasKPAuxiliaryDiscreteSeries a (e a) R)
    (hb : HasKPAuxiliaryDiscreteSeries b.val (e b.val) R)
    (hmb : C.HasAtMostOneCompetitor e R hδ Ω a b.val X)
    (hmw : C.HasAtMostOneCompetitor e R hδ Ω a w.val X)
    (hmatch : ∀ i : X, C.IsWeakFixedCentreLift e R hδ Ω i.val → (Ell) a i.val →
      ((Ell) b.val i.val → (Lift) b.val i.val) ∧ ((Ell) w.val i.val → (Lift) w.val i.val))
    (hfull : ¬ ∃ i : X, C.HasExactExceptions hδ Ω e R ∅ i.val)
    (hfb : C.HasFiniteOppositeTypes hδ b.val w.val (C.doubleNonelliptic e R hδ Ω b.val w.val Y 𝓑))
    (hfw : C.HasFiniteOppositeTypes hδ w.val b.val (C.doubleNonelliptic e R hδ Ω b.val w.val Y 𝓑)) :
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
    ∀ (N : Type) [Fintype N] (g : N → SchwartzBruhat ((W) b.val)) (f : N → SchwartzBruhat ((W) w.val)),
      (∀ k, Function.support (g k) ⊆ kpEllipticPowerLocus ((Tw) b.val)) →
      (∀ k, Function.support (f k) ⊆ kpEllipticPowerLocus ((Tw) w.val)) →
      HasKPCrossSpan (fun k => Character.distribution (ν b.val) (ρ b.val) (hρ b.val) (g k))
        (fun k => Character.distribution (ν w.val) (ρ w.val) (hρ w.val) (f k))
        (fun J k => kpIsotypicCharacter (ν b.val) hδ ((ι) b.val) J (g k))
        (fun J k => kpIsotypicCharacter (ν w.val) hδ ((ι) w.val) J (f k))
        {J ∈ C.doubleNonelliptic e R hδ Ω b.val w.val Y 𝓑 |
          C.HasEllipticStarComponent b.val Ω hδ J ∧ C.HasEllipticStarComponent w.val Ω hδ J} := by
  let : ∀ v : P, TopologicalSpace ((W) v) := fun v => (S v).topology
  let : ∀ v : P, MeasurableSpace ((W) v) := fun _ => borel _
  have : ∀ v : P, IsTopologicalGroup ((W) v) := fun v => (S v).isTopologicalGroup
  have : ∀ v : P, T2Space ((W) v) := fun v => (S v).t2Space
  have : ∀ v : P, LocallyCompactSpace ((W) v) := fun v => (S v).locallyCompactSpace
  have : ∀ v : P, TotallyDisconnectedSpace ((W) v) := fun v => (S v).totallyDisconnectedSpace
  have : ∀ v : P, BorelSpace ((W) v) := fun _ => ⟨rfl⟩
  intro ν hν hπ hρ hp N _ g f hg hf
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
  have hc (k : N) : HasKPCrossComparison u t D A d (g k) (f k) := by
    intro x hx he
    apply hd x hx
    rcases he with he | he
    · exact ⟨b,he.symm ▸ hg k⟩
    · exact ⟨w,he.symm ▸ hf k⟩
  have eqv (v : Y) (i : X) : M v i ↔ Nonempty ((π i v.val).Equiv (ρ v.val)) :=
    C.sector_lift_iff_equiv e R S ρ π₀ ht hδ π h i v.val (hX.1 _ i.property).2
  have he (v : Y) (i : X) (hi : M v i) (x : T v) : t v i x = u v x := by
    obtain ⟨l⟩ := (eqv v i).mp hi
    unfold t u
    rw [Character.distribution_eq_of_equiv _ _ _ l]
  let Φ (v : P) := kpIsotypicCharacter (ν v) hδ ((ι) v)
  have ad (i : X) (v : P) : Φ v i.val = Character.distribution (ν v) (π i v) (hπ i v) :=
    kpIsotypicCharacter_eq (ν v) (hπ i v) (h i v).2.2.1 (h i v).2.1
  let E := C.doubleNonelliptic e R hδ Ω b.val w.val Y 𝓑
  have wk (i : X) (hi : A i) : C.IsWeakFixedCentreLift e R hδ Ω i.val ∧ (Ell) a i.val :=
    ⟨⟨(hX.1 _ i.property).1,(hX.1 _ i.property).2,LiftsOutside.eventually C e R hδ hi⟩,
      C.elliptic_of_auxiliary_lift a hδ e R ha (hi ⟨a,hay⟩)⟩
  have listed (v y : Y) (x : N → T y) (hx : ∀ k, Function.support (x k) ⊆ kpEllipticPowerLocus ((Tw) y.val))
      (hfin : C.HasFiniteOppositeTypes hδ v.val y.val E) :
      ∃ L : Finset X, ∀ i, A i → ∀ k, t y i (x k) ≠ 0 → ∃ j ∈ L, Φ v.val i.val = Φ v.val j.val := by
    let H := {i : X | A i ∧ ∃ k, t y i (x k) ≠ 0}
    have fin' : ((fun i : X => Φ v.val i.val) '' H).Finite := by
      have fd (k : N) : (Φ v.val '' {J ∈ E | Φ y.val J (x k) ≠ 0}).Finite :=
        hfin (S v.val) (S y.val) (ν v.val) (ν y.val) (x k) (hx k)
      apply (((fb.union fw).image (fun i : X => Φ v.val i.val)).union (Set.finite_iUnion fd)).subset
      rintro _ ⟨i,⟨hi,k,hk⟩,rfl⟩
      obtain ⟨hweak,ha'⟩ := wk i hi
      by_cases hbi : (Ell) b.val i.val
      · exact .inl ⟨i,.inl ⟨hweak,ha',hbi⟩,rfl⟩
      by_cases hwi : (Ell) w.val i.val
      · exact .inl ⟨i,.inr ⟨hweak,ha',hwi⟩,rfl⟩
      refine .inr (Set.mem_iUnion.mpr ⟨k,i.val,⟨⟨hXB i.property,hweak,hi,hbi,hwi⟩,?_⟩,rfl⟩)
      rw [ad i y.val]
      exact hk
    obtain ⟨L,hL⟩ := finite_list H _ fin'
    exact ⟨L,fun i hi k hk => hL i ⟨hi,k,hk⟩⟩
  obtain ⟨Lb,hLb⟩ := listed b w f hf hfb
  obtain ⟨Lw,hLw⟩ := listed w b g hg hfw
  let L := Lb ∪ Lw ∪ fb.toFinset
  have sel (v : Y) : ∃ x, (D v x ∧ u v x ≠ 0) ∧
      ∀ i, (∃ j ∈ L, Φ v.val i.val = Φ v.val j.val) → ¬ M v i → t v i x = 0 := by
    obtain ⟨x,hx,hn,hsel⟩ := C.sector_type_tests e R S ρ π₀ ht hδ π h ν hπ hρ v.val L
    refine ⟨x,⟨hx,hn⟩,?_⟩
    rintro i ⟨j,hj,heq⟩ hmi
    by_contra hne
    apply hmi
    apply (eqv v i).mpr
    apply hsel i _ hne
    refine ⟨j,hj,?_⟩
    apply CharacterSeparation.nonempty_equiv_of_distribution_eq (ν v.val) (hπ i v.val) (hπ j v.val)
      (h i v.val).2.1 (h j v.val).2.1
    exact (ad i v.val).symm.trans (heq.trans (ad j v.val))
  choose z hz hz' using sel
  let Q := {i : X | i.val ∈ E ∧ C.HasEllipticStarComponent b.val Ω hδ i.val ∧
      C.HasEllipticStarComponent w.val Ω hδ i.val}
  have span : HasKPCrossSpan (fun k => u b (g k)) (fun k => u w (f k))
      (fun i k => t b i (g k)) (fun i k => t w i (f k)) Q := by
    refine HasKPCrossComparison.span hc hbw (fun k _ hx => ⟨(hg k hx).1.1,(hg k hx).2⟩)
      (fun k _ hx => ⟨(hf k hx).1.1,(hf k hx).2⟩) z hz M he ?_ ?_ Q ?_ ?_
    · intro i hi hmi k hk
      obtain ⟨j,hj,hij⟩ := hLb i hi k hk
      exact hz' b i ⟨j,Finset.mem_union_left _ (Finset.mem_union_left _ hj),hij⟩ hmi
    · intro i hi hmi k hk
      obtain ⟨j,hj,hij⟩ := hLw i hi k hk
      exact hz' w i ⟨j,Finset.mem_union_left _ (Finset.mem_union_right _ hj),hij⟩ hmi
    · intro i hi ho hbi hwi
      obtain ⟨hweak,ha'⟩ := wk i hi
      have hx : i ∈ B b.val := ⟨hweak,ha',C.elliptic_of_auxiliary_lift b.val hδ e R hb hbi⟩
      apply hfull
      refine ⟨i,hweak.1,hweak.2.1,?_,fun v hv => (Finset.notMem_empty v hv).elim⟩
      rintro ⟨v,_⟩
      by_cases hv : v ∈ Y
      · let y : Y := ⟨v,hv⟩
        change M y i
        by_cases hy : y = b
        · exact hy.symm ▸ hbi
        by_cases hy' : y = w
        · exact hy'.symm ▸ hwi
        by_contra hne
        exact ho y hy hy' (hz' y i ⟨i,Finset.mem_union_right _ (fb.mem_toFinset.mpr hx),rfl⟩ hne)
      exact hi ⟨v,hv⟩
    · rintro i hi _ hbi hwi ⟨k,hg',hf'⟩
      obtain ⟨hweak,ha'⟩ := wk i hi
      have hm := hmatch i hweak ha'
      exact ⟨⟨hXB i.property,hweak,hi,mt hm.1 hbi,mt hm.2 hwi⟩,
        C.sector_elliptic_value S hδ π h i b.val (ν b.val) (g k) (hg k) hg',
        C.sector_elliptic_value S hδ π h i w.val (ν w.val) (f k) (hf k) hf'⟩
  apply Submodule.span_mono _ span
  rintro _ ⟨i,hi,rfl⟩
  refine ⟨i.val,hi,?_⟩
  funext k
  change Φ b.val i.val _ * Φ w.val i.val _ = _
  rw [ad i b.val,ad i w.val]

end Langlands.KazhdanPatterson.KPTraceCoverData

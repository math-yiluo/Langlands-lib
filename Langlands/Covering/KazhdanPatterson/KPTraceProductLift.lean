import Langlands.Covering.KazhdanPatterson.KPDiscreteTraceNorm
import Langlands.Covering.KazhdanPatterson.KPTraceProductCancellation

/-! # A discrete lift from two normalized product comparisons -/

namespace Langlands.KazhdanPatterson

open MeasureTheory JacquetLanglands HarmonicAnalysis Finset
open NormalizedTwoCocycle.Extension (projection)
open Classification (HasScalarCharacter)

attribute [local instance] trivialCoefficientAction

/-- Repeated factors in either comparison are allowed. -/
theorem kpTraceRangeCancellation {V S J Y : Type} [Fintype V] [Fintype S] [Fintype J]
    {X : V → Type} (R : ∀ v, S ⊕ J → X v → ℂ) (L : ∀ v, X v → ℂ)
    (R₀ : J → Y → ℂ) (L₀ : Y → ℂ) (hnorm : ∀ v, KPTraceRangeNorm (R v) (L v))
    (h : ∀ x : ∀ v, X v, ∑ a, ∏ v, R v (.inl a) (x v) = ∏ v, L v (x v))
    (hfull : ∀ (y : Y) (x : ∀ v, X v), ∑ j, R₀ j y * ∏ v, R v (.inr j) (x v) =
      L₀ y * ∏ v, L v (x v)) : ∃ s : Finset J, ∀ y, ∑ j ∈ s, R₀ j y = L₀ y := by
  classical
  let I := fun v => Set.range (R v)
  let : ∀ v, Fintype (I v) := fun v => Fintype.ofFinite _
  let T := fun v (b : I v) => b.val
  let p := fun (a : S) (v : V) => Set.rangeFactorization (R v) (.inl a)
  let q := fun (j : J) (v : V) => Set.rangeFactorization (R v) (.inr j)
  let m := fun i : ∀ v, I v => #{a | p a = i}
  have hb (x : ∀ v, X v) : ∏ v, L v (x v) = ∑ i, (m i : ℂ) * ∏ v, T v (i v) (x v) := by
    rw [← h]
    have he := sum_fiberwise' univ p (fun i => ∏ v, T v (i v) (x v))
    simp only [sum_const, nsmul_eq_mul] at he
    exact he.symm
  obtain ⟨i, _, hi⟩ := kpTraceProductCancellation T L m R₀ L₀ q
    (fun v => hnorm v) hb (fun y x => (hfull y x).symm)
  exact ⟨_, hi⟩

/-- The two product comparisons use the same auxiliary linear functions.
The distinguished factor requires no a priori square integrability on the cover. -/
def KPTraceProductLiftStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (n : ℕ) [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F),
    (H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) →
    ∀ (c : ℤ)
      (hc : ∀ s, (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
      (ψ : ∀ s, (typeASteinbergProjection s F).ker →* rootsOfUnity n F),
    (∀ s α x y, ψ s (typeASteinbergDefect α x y) = H⁻¹ x y) →
    let Ks : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F) :=
      fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0
    let Gs : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F) :=
      fun s => (Ks s).pointwiseMul (determinantTwist H c)
    ∀ (D : ∀ s, LocalSplitData (projection (Gs s)))
      (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (r : ℕ), 0 < r →
    let K := Ks r
    let G := Gs r
    letI := (D r).topology
    haveI := (D r).isTopologicalGroup
    haveI := LocalFieldTopology.t2Space F
    haveI := LocalFieldTopology.generalLinear_t2Space F r
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F r
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
    haveI := (D r).t2Space
    haveI := (D r).locallyCompactSpace
    haveI := (D r).totallyDisconnectedSpace
    let Q := G.Extension ⧸ Subgroup.center G.Extension
    letI : MeasurableSpace Q := borel Q
    haveI : BorelSpace Q := ⟨rfl⟩
    letI : MeasurableSpace (GeneralLinear r F) := borel _
    letI : BorelSpace (GeneralLinear r F) := ⟨rfl⟩
    letI : MeasurableSpace G.Extension := borel _
    letI : BorelSpace G.Extension := ⟨rfl⟩
    ∀ [MeasurableSpace Fˣ] [BorelSpace Fˣ] [MeasurableSpace (Subgroup.center G.Extension)]
      [BorelSpace (Subgroup.center G.Extension)] (μ₀ : Measure Fˣ) [μ₀.IsHaarMeasure]
      (ν : Measure G.Extension) [ν.IsHaarMeasure],
    ∃ (μ : Measure (GeneralLinear r F)) (νZ : Measure (Subgroup.center G.Extension))
      (_ : μ.IsHaarMeasure), νZ.IsHaarMeasure ∧
    ∀ (μZ : Measure Q) [μZ.IsHaarMeasure] {W : Type} [AddCommGroup W] [Module ℂ W]
      (π : Representation ℂ (GeneralLinear r F) W) (hπ : IsSquareIntegrable π), π.IsIrreducible →
    ∀ ω : Fˣ →* ℂˣ, IsOpen (ω.ker : Set Fˣ) → HasScalarCharacter π GeneralLinear.scalar ω →
      (∀ z : rootsOfUnity n F, ω z.val = 1) →
    ∀ {ι : Type} [Fintype ι] (L : ι → KPGenuineSmoothRep.{0,0} G (D r).topology ε)
      (ha : ∀ i, IsAdmissible (L i).obj.representation), (∀ i, (L i).obj.IsIrreducible) →
    ∀ χ : ∀ i, UnitaryCentralCharacter (L i).obj.representation,
    (∀ i j, (χ i).character = (χ j).character) →
    ∀ {V S : Type} [Fintype V] [Fintype S] {X : V → Type}
      (R : ∀ v, S ⊕ ι → X v → ℂ) (A : ∀ v, X v → ℂ),
    (∀ v, KPTraceRangeNorm (R v) (A v)) →
    (∀ x : ∀ v, X v, ∑ a, ∏ v, R v (.inl a) (x v) = ∏ v, A v (x v)) →
    (∀ (f : SchwartzBruhat (GeneralLinear r F)) (ft : SchwartzBruhat G.Extension),
      (∀ y, ft y ≠ 0 → y ∈ determinantPowerPreimage G n ∧ IsRegularSemisimple (projection G y)) →
      AreKPCentralAverageMatching hn K H c ε μ₀ νZ ω f ft →
      ∀ x : ∀ v, X v,
      ∑ i, Character.distribution ν (L i).obj.representation (ha i) ft * ∏ v, R v (.inr i) (x v) =
        ((LocalField.residueNormalizedAbsoluteValue F (n : F) : ℂ) ^ r *
          ((kpCharacterLiftConstant F r n c)⁻¹ : ℂ)) * Character.distribution μ π hπ.isAdmissible f *
          ∏ v, A v (x v)) →
    ∃ i, (∀ (η : Measure Q) [η.IsHaarMeasure], (L i).obj.IsSquareIntegrableModuloCenter η) ∧
      IsKPCharacterLift hn K H c (D r) ε (L i).obj.representation π

set_option maxHeartbeats 3200000 in
theorem kpTraceProductLift : KPTraceProductLiftStatement := by
  classical
  intro F _ _ _ _ _ n _ hζ hn hA H hH c hc ψ hψ Ks Gs D ε r hr K G
  let := (D r).topology
  have := (D r).isTopologicalGroup
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  have := (D r).t2Space
  have := (D r).locallyCompactSpace
  have := (D r).totallyDisconnectedSpace
  intro Q
  let : MeasurableSpace Q := borel Q
  have : BorelSpace Q := ⟨rfl⟩
  let : MeasurableSpace (GeneralLinear r F) := borel _
  have : BorelSpace (GeneralLinear r F) := ⟨rfl⟩
  let : MeasurableSpace G.Extension := borel _
  have : BorelSpace G.Extension := ⟨rfl⟩
  intro _ _ _ _ μ₀ _ ν _
  obtain ⟨μ, νZ, hμ, hνZ, hall⟩ := kpFiniteTraceLift F n hζ hn hA H hH c hc ψ hψ D ε r hr μ₀ ν
  refine ⟨μ, νZ, hμ, hνZ, ?_⟩
  intro μZ _ W _ _ π hπ hi ω ho hact hω ι _ L ha hir χ he V S _ _ X R A hnorm h hfull
  let Y := {p : SchwartzBruhat (GeneralLinear r F) × SchwartzBruhat G.Extension //
    (∀ y, p.2 y ≠ 0 → y ∈ determinantPowerPreimage G n ∧ IsRegularSemisimple (projection G y)) ∧
    AreKPCentralAverageMatching hn K H c ε μ₀ νZ ω p.1 p.2}
  let R₀ := fun i (p : Y) => Character.distribution ν (L i).obj.representation (ha i) p.val.2
  let L₀ := fun p : Y => ((LocalField.residueNormalizedAbsoluteValue F (n : F) : ℂ) ^ r *
    ((kpCharacterLiftConstant F r n c)⁻¹ : ℂ)) * Character.distribution μ π hπ.isAdmissible p.val.1
  obtain ⟨s, hs⟩ := kpTraceRangeCancellation R A R₀ L₀ hnorm h
    (fun p => hfull p.val.1 p.val.2 p.property.1 p.property.2)
  have hcomp (p : Y) : ∑ i : s, R₀ i.val p = L₀ p := by
    rw [← hs p]
    exact Finset.sum_attach s (fun i => R₀ i p)
  obtain ⟨i, hi⟩ := hall μZ π hπ hi ω ho hact hω (fun i : s => L i.val)
    (fun i => ha i.val) (fun i => hir i.val) (fun i => χ i.val) (fun i j => he i.val j.val)
    (fun f ft hreg hmatch => hcomp ⟨(f, ft), hreg, hmatch⟩)
  exact ⟨i.val, hi⟩

end Langlands.KazhdanPatterson

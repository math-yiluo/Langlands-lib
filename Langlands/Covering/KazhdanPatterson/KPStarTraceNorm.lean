import Langlands.Covering.KazhdanPatterson.KPDiscreteTraceNorm

/-! # Discrete trace norms for explicit star pullbacks -/

namespace Langlands.KazhdanPatterson

open MeasureTheory JacquetLanglands HarmonicAnalysis
open NormalizedTwoCocycle.Extension (projection)
open Classification (HasScalarCharacter)

attribute [local instance] trivialCoefficientAction

set_option maxHeartbeats 1200000 in
/-- Evaluate a finite trace comparison using only explicit star pullbacks and
Haar measures agreeing on local sheets. -/
theorem kpStarTraceCharacter {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {r n : ℕ} [NeZero n] [Fintype (rootsOfUnity n F)]
    (hn : (n : F) ≠ 0) (κ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) :
    let τ := κ.pointwiseMul (determinantTwist H c)
    ∀ D : LocalSplitData (projection τ),
    letI := D.topology
    letI := D.isTopologicalGroup
    letI := LocalFieldTopology.t2Space F
    letI := LocalFieldTopology.generalLinear_t2Space F r
    letI := LocalFieldTopology.generalLinear_locallyCompactSpace F r
    letI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
    letI := D.t2Space
    letI := D.locallyCompactSpace
    letI := D.totallyDisconnectedSpace
    letI : MeasurableSpace (GeneralLinear r F) := borel _
    letI : BorelSpace (GeneralLinear r F) := ⟨rfl⟩
    letI : MeasurableSpace τ.Extension := borel _
    letI : BorelSpace τ.Extension := ⟨rfl⟩
    ∀ (μ : Measure (GeneralLinear r F)) [μ.IsHaarMeasure] (ν : Measure τ.Extension) [ν.IsHaarMeasure],
    (∀ y : τ.Extension, ∃ U : Set τ.Extension, IsOpen U ∧ y ∈ U ∧ Set.InjOn (projection τ) U ∧
      ∀ J ⊆ U, μ (projection τ '' J) = ν J) →
    ∀ (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)),
    ∀ {W : Type} [AddCommGroup W] [Module ℂ W] (π : Representation ℂ (GeneralLinear r F) W)
      (hπ : IsAdmissible π), π.IsIrreducible →
    ∀ {ι : Type} {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
      (ρ : ∀ i, Representation ℂ τ.Extension (V i)) (hρ : ∀ i, IsAdmissible (ρ i))
      (s : Finset ι) (m : ι → ℂ) (C : ℂ), (∀ i ∈ s, (ρ i).IsIrreducible) →
    (∀ (f : SchwartzBruhat (GeneralLinear r F)) (ft : SchwartzBruhat τ.Extension),
      (∀ y, ft y ≠ 0 → y ∈ determinantPowerPreimage τ n ∧ IsRegularSemisimple (projection τ y)) →
      (∀ z, f z = kpStarPullback hn κ H c ε ft z) →
      ∑ i ∈ s, m i * Character.distribution ν (ρ i) (hρ i) ft = C * Character.distribution μ π hπ f) →
    ∀ x : GeneralLinear r F, IsRegularSemisimple (x ^ n) →
    ∃ (a : ι → ℂ) (b : GeneralLinear r F → ℂ),
      (∀ i ∈ s, HasCharacterValue (ρ i) (hρ i) (kpTwistedStarMap hn κ H c x) (a i)) ∧
      (∀ t, t ^ n = x ^ n → HasCharacterValue π hπ t (b t)) ∧
      (kpWeylDiscriminantFactor (x ^ n) : ℂ) *
        (LocalField.residueNormalizedAbsoluteValue F (n : F) : ℂ) ^ r * (∑ i ∈ s, m i * a i) =
        C * ∑ᶠ (t : GeneralLinear r F) (_ : t ^ n = x ^ n),
          (kpWeylDiscriminantFactor t : ℂ) * b t * (ε.val (kpTwistedStarLiftRatio hn κ H c x t) : ℂ) := by
  classical
  intro τ D
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  have := LocalFieldTopology.generalLinear_secondCountableTopology F r
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  have := localSplit_secondCountableTopology τ D
  let : MeasurableSpace (GeneralLinear r F) := borel _
  have : BorelSpace (GeneralLinear r F) := ⟨rfl⟩
  let : MeasurableSpace τ.Extension := borel _
  have : BorelSpace τ.Extension := ⟨rfl⟩
  intro μ _ ν _ hvol ε W _ _ π hπ hi ι V _ _ ρ hρ s m C hirr htr x hx
  have := BaseChange.generalLinear_isMulRightInvariant F r μ
  have hb (t : GeneralLinear r F) (ht : t ^ n = x ^ n) : ∃ b, HasCharacterValue π hπ t b :=
    BaseChange.ordinaryRegularSemisimpleCharacterValues_charZero F r π hπ hi t
      (kpRegular_of_regular_pow (show IsRegularSemisimple (t ^ n) by rw [ht]; exact hx))
  choose! b hb using hb
  have ha (i : ι) (h : i ∈ s) : ∃ a, HasCharacterValue (ρ i) (hρ i) (kpTwistedStarMap hn κ H c x) a := by
    apply coverRegularValues τ D hn (fun z => Subtype.ext z.property) (ρ i) (hρ i) (hirr i h)
    rwa [show projection τ (kpTwistedStarMap hn κ H c x) = x ^ n from projection_kpTwistedStarMap hn κ H c x]
  choose! a ha using ha
  let Θ (i : ι) := Character.distribution ν (ρ i) (hρ i)
  have hv := kpRegularStarLocalValue hn κ H c ε D μ ν (Character.distribution μ π hπ)
    (∑ i ∈ s, m i • Θ i) C b x hx (fun t ht => hb t ht μ) (hvol _) (by
      intro ft hft
      let f : SchwartzBruhat (GeneralLinear r F) :=
        ⟨_, kpStarPullback_mem hn κ H c D ε ft (fun y hy => (hft y hy).2)
          (kpRegularStarContinuity hn κ H c D)⟩
      refine ⟨f, fun _ => rfl, ?_⟩
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      exact htr f ft hft (fun _ => rfl))
  have hv' := hasLocalValue_sum s ν Θ m a (kpTwistedStarMap hn κ H c x) (fun i h => ha i h ν)
  refine ⟨a, b, ha, hb, ?_⟩
  rw [hv'.unique hv]
  have hn0 : (LocalField.residueNormalizedAbsoluteValue F (n : F) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (AbsoluteValue.pos _ hn).ne'
  have hd := (kpWeylFactor_regular hx).1
  field_simp

/-- On the graph of the explicit star pullback the chosen sheet normalization
suffices for the local norm condition. -/
def KPStarTraceNormStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (n : ℕ) [NeZero n] [Fintype (rootsOfUnity n F)] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F),
    (H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) →
    ∀ r : ℕ, 0 < r →
    ∀ (c : ℤ)
      (hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
      (ψ : (typeASteinbergProjection r F).ker →* rootsOfUnity n F),
    (∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y) →
    let K : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F) :=
      steinbergKPCocycle hc ψ n hn hA H 0
    let G : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F) :=
      K.pointwiseMul (determinantTwist H c)
    ∀ (D : LocalSplitData (projection G)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)),
    letI := D.topology
    haveI := D.isTopologicalGroup
    haveI := LocalFieldTopology.t2Space F
    haveI := LocalFieldTopology.generalLinear_t2Space F r
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F r
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
    haveI := D.t2Space
    haveI := D.locallyCompactSpace
    haveI := D.totallyDisconnectedSpace
    let Q := G.Extension ⧸ Subgroup.center G.Extension
    letI : MeasurableSpace Q := borel Q
    haveI : BorelSpace Q := ⟨rfl⟩
    letI : MeasurableSpace (GeneralLinear r F) := borel _
    letI : BorelSpace (GeneralLinear r F) := ⟨rfl⟩
    letI : MeasurableSpace G.Extension := borel _
    letI : BorelSpace G.Extension := ⟨rfl⟩
    ∀ (μ : Measure (GeneralLinear r F)) [μ.IsHaarMeasure] (ν : Measure G.Extension) [ν.IsHaarMeasure],
    (∀ y : G.Extension, ∃ U : Set G.Extension, IsOpen U ∧ y ∈ U ∧ Set.InjOn (projection G) U ∧
      ∀ J ⊆ U, μ (projection G '' J) = ν J) →
    ∀ (μZ : Measure Q) [μZ.IsHaarMeasure] {W : Type} [AddCommGroup W] [Module ℂ W]
      (π : Representation ℂ (GeneralLinear r F) W) (hπ : IsSquareIntegrable π), π.IsIrreducible →
    ∀ ω : Fˣ →* ℂˣ, HasScalarCharacter π GeneralLinear.scalar ω →
      (∀ z : rootsOfUnity n F, ω z.val = 1) →
    ∀ {ι : Type} (ρ : ι → KPGenuineSmoothRep.{0,0} G D.topology ε)
      (ha : ∀ i, (ρ i).obj.IsAdmissible), (∀ i, (ρ i).obj.IsIrreducible) →
      (∀ i, (ρ i).obj.IsSquareIntegrableModuloCenter μZ) →
    ∀ χ : ∀ i, UnitaryCentralCharacter (ρ i).obj.representation,
    (∀ i j, (χ i).character = (χ j).character) →
    let X := {p : SchwartzBruhat (GeneralLinear r F) × SchwartzBruhat G.Extension //
      (∀ y, p.2 y ≠ 0 → y ∈ determinantPowerPreimage G n ∧ IsRegularSemisimple (projection G y)) ∧
      ∀ z, p.1 z = kpStarPullback hn K H c ε p.2 z}
    KPTraceRangeNorm (fun i (p : X) => Character.distribution ν (ρ i).obj.representation (ha i) p.val.2)
      (fun p => ((LocalField.residueNormalizedAbsoluteValue F (n : F) : ℂ) ^ r *
        ((kpCharacterLiftConstant F r n c)⁻¹ : ℂ)) * Character.distribution μ π hπ.isAdmissible p.val.1)

set_option maxHeartbeats 1600000 in
theorem kpStarTraceNorm : KPStarTraceNormStatement := by
  classical
  intro F _ _ _ _ _ n _ _ hζ hn hA H hH r hr c hc ψ hψ K G D ε
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  intro Q
  let : MeasurableSpace Q := borel Q
  have : BorelSpace Q := ⟨rfl⟩
  let : MeasurableSpace (GeneralLinear r F) := borel _
  have : BorelSpace (GeneralLinear r F) := ⟨rfl⟩
  let : MeasurableSpace G.Extension := borel _
  have : BorelSpace G.Extension := ⟨rfl⟩
  intro μ _ ν _ hvol μZ _ W _ _ π hπ hi ω hact hω ι ρ ha hir hs χ he X
  let R := fun i (p : X) => Character.distribution ν (ρ i).obj.representation (ha i) p.val.2
  intro _ m h
  choose rep hrep using fun b : Set.range R => b.property
  have hne (a b : Set.range R) (hab : Nonempty ((ρ (rep a)).obj.representation.Equiv
      (ρ (rep b)).obj.representation)) : a = b := by
    obtain ⟨e⟩ := hab
    apply Subtype.ext
    rw [← hrep a, ← hrep b]
    funext p
    exact DFunLike.congr_fun (Character.distribution_eq_of_equiv ν (ha (rep a)) (ha (rep b)) e) p.val.2
  refine kpEllipticComparisonNorm F n hζ hn hA H hH r hr c hc ψ hψ D ε μZ π hπ hi ω hact hω
    (fun b => (ρ (rep b)).obj.representation) (fun b => ⟨ha (rep b), hs (rep b)⟩)
    (fun b => hir (rep b)) (fun b => (ρ (rep b)).property) hne (fun b => χ (rep b))
    (fun a b => he (rep a) (rep b)) m ?_
  intro x hx
  obtain ⟨a, b, hv, hb, heq⟩ := kpStarTraceCharacter hn K H c D μ ν hvol ε π hπ.isAdmissible hi
    (fun b => (ρ (rep b)).obj.representation) (fun b => ha (rep b)) Finset.univ m
    ((LocalField.residueNormalizedAbsoluteValue F (n : F) : ℂ) ^ r *
      ((kpCharacterLiftConstant F r n c)⁻¹ : ℂ)) (fun b _ => hir (rep b)) (by
      intro f ft hreg hp
      let p : X := ⟨(f, ft), hreg, hp⟩
      refine Eq.trans ?_ (h p)
      exact Finset.sum_congr rfl fun b _ => congrArg (m b * ·) (congrFun (hrep b) p)) x hx.1
  exact ⟨a, b, fun i => hv i (Finset.mem_univ _), hb, heq⟩

end Langlands.KazhdanPatterson

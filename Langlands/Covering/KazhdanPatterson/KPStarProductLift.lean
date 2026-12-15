import Langlands.Covering.KazhdanPatterson.KPStarTraceNorm
import Langlands.Covering.KazhdanPatterson.KPTraceProductLift
import Langlands.Covering.KazhdanPatterson.KPScalarPowerLiftTransport
import Langlands.Covering.KazhdanPatterson.KPFixedCentreScalarPower
import Langlands.Covering.KazhdanPatterson.KPGoodRegularSupportProof
import Langlands.Covering.KazhdanPatterson.KPCharacterLocalIntegrabilityProof

/-! # Scalar power lift from star pullback comparisons -/

namespace Langlands.KazhdanPatterson

open MeasureTheory JacquetLanglands HarmonicAnalysis Finset
open NormalizedTwoCocycle.Extension (projection)
open Classification (HasScalarCharacter)
open private unique_integral_weight from Langlands.Covering.KazhdanPatterson.KPFiniteTraceLift

attribute [local instance] trivialCoefficientAction

theorem KPTraceRangeNorm.unique_of_sum {I X : Type} [Fintype I] {R : I → X → ℂ} {L : X → ℂ}
    (h : KPTraceRangeNorm R L) (hs : ∀ x, ∑ i, R i x = L x) : ∃ i : I, ∀ j : I, j = i := by
  classical
  let := Fintype.ofFinite (Set.range R)
  let p := Set.rangeFactorization R
  let m := fun b : Set.range R => (#{i | p i = b} : ℂ)
  have hm (b : Set.range R) : ∃ k : ℕ, m b = k ∧ k ≠ 0 := by
    obtain ⟨i, hi⟩ := b.property
    exact ⟨_, rfl, card_ne_zero.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, Subtype.ext hi⟩⟩⟩
  have he (a : Set.range R → ℂ) : ∑ b, m b * a b = ∑ i, a (p i) := by
    simpa only [sum_const, nsmul_eq_mul] using sum_fiberwise' univ p a
  have hn := h m (fun x => (he (fun b => b.val x)).trans (hs x))
  obtain ⟨b, hb⟩ := unique_integral_weight m hm hn
  have hc := hb (fun _ => 1)
  rw [he, sum_const, card_univ, nsmul_eq_mul, mul_one] at hc
  exact Fintype.card_eq_one_iff.mp (by exact_mod_cast hc)

/-- Haar measures agreeing on local sheets give the required normalization
for comparisons of regular tests with their explicit star pullbacks. -/
def KPStarProductLiftStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (n : ℕ) [NeZero n] [Fintype (rootsOfUnity n F)] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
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
    ∀ (μ : Measure (GeneralLinear r F)) [μ.IsHaarMeasure] (ν : Measure G.Extension) [ν.IsHaarMeasure],
    (∀ y : G.Extension, ∃ U : Set G.Extension, IsOpen U ∧ y ∈ U ∧ Set.InjOn (projection G) U ∧
      ∀ J ⊆ U, μ (projection G '' J) = ν J) →
    ∀ {W : Type} [AddCommGroup W] [Module ℂ W]
      (π : Representation ℂ (GeneralLinear r F) W) (hπ : IsSquareIntegrable π), π.IsIrreducible →
    ∀ ω : Fˣ →* ℂˣ, HasScalarCharacter π GeneralLinear.scalar ω →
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
      (∀ z, f z = kpStarPullback hn K H c ε ft z) →
      ∀ x : ∀ v, X v,
      ∑ i, Character.distribution ν (L i).obj.representation (ha i) ft * ∏ v, R v (.inr i) (x v) =
        ((LocalField.residueNormalizedAbsoluteValue F (n : F) : ℂ) ^ r *
          ((kpCharacterLiftConstant F r n c)⁻¹ : ℂ)) * Character.distribution μ π hπ.isAdmissible f *
          ∏ v, A v (x v)) →
    HasKPScalarPowerLift hn K H c (D r) ε ω π

set_option maxHeartbeats 4200000 in
theorem kpStarProductLift : KPStarProductLiftStatement := by
  classical
  intro F _ _ _ _ _ n _ _ hζ hn hA H hH c hc ψ hψ Ks Gs D ε r hr K G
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
  intro μ _ ν _ hvol W _ _ π hπ hi ω hact hω ι _ L ha hir χ he V S _ _ X R A hnorm h hfull
  let Y := {p : SchwartzBruhat (GeneralLinear r F) × SchwartzBruhat G.Extension //
    (∀ y, p.2 y ≠ 0 → y ∈ determinantPowerPreimage G n ∧ IsRegularSemisimple (projection G y)) ∧
    ∀ z, p.1 z = kpStarPullback hn K H c ε p.2 z}
  let R₀ := fun i (p : Y) => Character.distribution ν (L i).obj.representation (ha i) p.val.2
  let L₀ := fun p : Y => ((LocalField.residueNormalizedAbsoluteValue F (n : F) : ℂ) ^ r *
    ((kpCharacterLiftConstant F r n c)⁻¹ : ℂ)) * Character.distribution μ π hπ.isAdmissible p.val.1
  obtain ⟨s, hs⟩ := kpTraceRangeCancellation R A R₀ L₀ hnorm h
    (fun p => hfull p.val.1 p.val.2 p.property.1 p.property.2)
  have hcomp (p : Y) : ∑ i : s, R₀ i.val p = L₀ p := by
    rw [← hs p]
    exact Finset.sum_attach s (fun i => R₀ i p)
  let d := (LocalField.residueNormalizedAbsoluteValue F (n : F) : ℂ) ^ r
  let C := (kpCharacterLiftConstant F r n c : ℂ)⁻¹
  have hd : d ≠ 0 := pow_ne_zero r (Complex.ofReal_ne_zero.mpr (AbsoluteValue.pos _ hn).ne')
  have hvals := kpStarTraceCharacter hn K H c (D r) μ ν hvol ε π hπ.isAdmissible hi
    (fun i : s => (L i.val).obj.representation) (fun i => ha i.val) univ (fun _ => 1) (d * C)
    (fun i _ => hir i.val) (fun f ft hreg hp => by
      simpa only [one_mul] using hcomp ⟨(f, ft), hreg, hp⟩)
  have hsq : ∀ (η : Measure Q) [η.IsHaarMeasure], ∀ i : s,
      (L i.val).obj.IsSquareIntegrableModuloCenter η := by
    intro η _ i
    refine kpFiniteCharacterDiscrete F n hζ hn hA H hH c hc ψ hψ D ε r hr
      (SmoothRep.of π hπ.isAdmissible.1) hπ.isAdmissible hi hπ s (fun j => L j.val) (fun j => ha j.val)
      C (fun j => hir j.val) ?_ η i ⟨χ i.val⟩
    intro x hx
    obtain ⟨a, b, hv, hb, eq⟩ := hvals x hx
    refine ⟨a, b, fun k => hv k (mem_univ _), hb, ?_⟩
    simp only [one_mul] at eq
    rw [mul_comm _ d, mul_assoc d, mul_assoc d C] at eq
    exact mul_left_cancel₀ hd eq
  let μZ : Measure Q := Measure.haar
  have hlocal : KPTraceRangeNorm (fun i : s => R₀ i.val) L₀ :=
    kpStarTraceNorm F n hζ hn hA H hH r hr c (hc r) (ψ r) (hψ r) (D r) ε μ ν hvol μZ π hπ hi
      ω hact hω (fun i : s => L i.val) (fun i => ha i.val) (fun i => hir i.val) (hsq μZ)
      (fun i => χ i.val) (fun i j => he i.val j.val)
  obtain ⟨i, hu⟩ := hlocal.unique_of_sum hcomp
  have hLift : IsKPCharacterLift hn K H c (D r) ε (L i.val).obj.representation π := by
    refine ⟨hir _, (L _).property, hi, ha _, hπ.isAdmissible, ?_⟩
    intro x hx
    obtain ⟨a, b, hv, hb, eq⟩ := hvals x hx
    refine ⟨a i, b, hv i (mem_univ _), hb, ?_⟩
    have : Subsingleton s := ⟨fun j k => (hu j).trans (hu k).symm⟩
    rw [Fintype.sum_subsingleton _ i, one_mul, mul_comm _ d, mul_assoc d, mul_assoc d C] at eq
    exact mul_left_cancel₀ hd eq
  have hp := IsKPCharacterLift.scalarPower_of_support hn H c kpGoodRegularSupport
    kpCharacterLocalIntegrability hζ hH hr (hc r) (ψ r) (hψ r) hA (D r) ε (χ i.val).character
    (L i.val) hLift hact (χ i.val).acts
  refine ⟨L i.val, fun η _ => SmoothRep.IsSquareIntegrableModuloCenter.isEssentiallySquareIntegrableModuloCenter
    (π := (L i.val).obj) (hsq η i), ?_, hLift⟩
  intro a v
  rw [← hp a]
  exact (χ i.val).acts ⟨_, scalarPowerLift_mem_center G n hA a⟩ v

end Langlands.KazhdanPatterson

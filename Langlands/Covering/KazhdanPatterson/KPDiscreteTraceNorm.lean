import Langlands.Covering.KazhdanPatterson.KPFiniteTraceLift

/-! # The coefficient norm on distinct local trace functions -/

namespace Langlands.KazhdanPatterson

open MeasureTheory JacquetLanglands HarmonicAnalysis
open NormalizedTwoCocycle.Extension (projection)
open Classification (HasScalarCharacter)

attribute [local instance] trivialCoefficientAction

/-- Every expansion in the distinct functions occurring in `R` has norm one. -/
def KPTraceRangeNorm {ι X : Type} (R : ι → X → ℂ) (L : X → ℂ) : Prop :=
  ∀ [Fintype (Set.range R)] (m : Set.range R → ℂ),
    (∀ x, ∑ b, m b * b.val x = L x) → ∑ b, ‖m b‖ ^ 2 = 1

/-- A discrete family in one central character satisfies the norm condition
on the space of matching pairs with regular determinant-power support. -/
def KPDiscreteTraceNormStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (n : ℕ) [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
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
    ∀ [MeasurableSpace Fˣ] [BorelSpace Fˣ] [MeasurableSpace (Subgroup.center G.Extension)]
      [BorelSpace (Subgroup.center G.Extension)] (μ₀ : Measure Fˣ) [μ₀.IsHaarMeasure]
      (ν : Measure G.Extension) [ν.IsHaarMeasure],
    ∃ (μ : Measure (GeneralLinear r F)) (νZ : Measure (Subgroup.center G.Extension))
      (_ : μ.IsHaarMeasure), νZ.IsHaarMeasure ∧
    ∀ (μZ : Measure Q) [μZ.IsHaarMeasure] {W : Type} [AddCommGroup W] [Module ℂ W]
      (π : Representation ℂ (GeneralLinear r F) W) (hπ : IsSquareIntegrable π), π.IsIrreducible →
    ∀ ω : Fˣ →* ℂˣ, IsOpen (ω.ker : Set Fˣ) → HasScalarCharacter π GeneralLinear.scalar ω →
      (∀ z : rootsOfUnity n F, ω z.val = 1) →
    ∀ {ι : Type} (ρ : ι → KPGenuineSmoothRep.{0,0} G D.topology ε)
      (ha : ∀ i, (ρ i).obj.IsAdmissible), (∀ i, (ρ i).obj.IsIrreducible) →
      (∀ i, (ρ i).obj.IsSquareIntegrableModuloCenter μZ) →
    ∀ χ : ∀ i, UnitaryCentralCharacter (ρ i).obj.representation,
    (∀ i j, (χ i).character = (χ j).character) →
    let X := {p : SchwartzBruhat (GeneralLinear r F) × SchwartzBruhat G.Extension //
      (∀ y, p.2 y ≠ 0 → y ∈ determinantPowerPreimage G n ∧ IsRegularSemisimple (projection G y)) ∧
      AreKPCentralAverageMatching hn K H c ε μ₀ νZ ω p.1 p.2}
    KPTraceRangeNorm (fun i (p : X) => Character.distribution ν (ρ i).obj.representation (ha i) p.val.2)
      (fun p => ((LocalField.residueNormalizedAbsoluteValue F (n : F) : ℂ) ^ r *
        ((kpCharacterLiftConstant F r n c)⁻¹ : ℂ)) * Character.distribution μ π hπ.isAdmissible p.val.1)

set_option maxHeartbeats 1600000 in
theorem kpDiscreteTraceNorm : KPDiscreteTraceNormStatement := by
  classical
  intro F _ _ _ _ _ n _ hζ hn hA H hH r hr c hc ψ hψ K G D ε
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
  intro _ _ _ _ μ₀ _ ν _
  obtain ⟨μ, νZ, hμ, hνZ, hall⟩ := kpFiniteTraceNorm F n hζ hn hA H hH r hr c hc ψ hψ D ε μ₀ ν
  refine ⟨μ, νZ, hμ, hνZ, ?_⟩
  intro μZ _ W _ _ π hπ hi ω ho hact hω ι ρ ha hir hs χ he X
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
  refine (hall μZ π hπ hi ω ho hact hω (fun b => (ρ (rep b)).obj.representation)
    (fun b => ⟨ha (rep b), hs (rep b)⟩) (fun b => hir (rep b)) (fun b => (ρ (rep b)).property)
    hne (fun b => χ (rep b)) (fun a b => he (rep a) (rep b)) m ?_).1
  intro f ft hreg hmatch
  let p : X := ⟨(f, ft), hreg, hmatch⟩
  refine Eq.trans ?_ (h p)
  exact Finset.sum_congr rfl fun b _ => congrArg (m b * ·) (congrFun (hrep b) p)

end Langlands.KazhdanPatterson

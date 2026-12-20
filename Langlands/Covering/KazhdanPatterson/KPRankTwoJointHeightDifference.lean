import Langlands.Covering.KazhdanPatterson.KPRankTwoJointSplitComparison
import Langlands.Covering.KazhdanPatterson.KPRankTwoLocalOrbitWeight

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace Langlands.KazhdanPatterson.RankTwoMoments
open _root_.MeasureTheory _root_.MeasureTheory.Measure QuotientIntegration BaseChange JacquetLanglands
open TraceFormula Global KTheory KPArchRadial
open GeneralLinear (scalar)
open scoped Classical NNReal
attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

open Langlands.GroupScheme Langlands.Global.AdelicGroupPoints
  Langlands.Global.GeneralLinearStandardFamily Langlands.Global.GeneralLinearGroupPoints
  Langlands.Global.ArthurParabolicSpaces Langlands.Global.ArthurTruncation
  Langlands.Global.AdelicSiegelFactors Langlands.GroupScheme.RealTorusSpace
  Langlands.Global.RestrictionSplitCentre
open Langlands.GroupScheme.GeneralLinear (diagonalMatrixUnits)
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 350000
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {C : KPTraceCoverData hζ 2 0} {he : Even n}
local notation "I" => NumberField.InfinitePlace K
local notation "G" => AdelicGL K 2
local notation "H" => AdelicGL.determinantNormOne K 2
local notation "Δ" => adelicDeterminantNormOneRational K 2
local notation "R" => kpTraceNormOneEmbedding K 2
local notation "X" => RationalGL K 2
local notation "L" => fun w => GeneralLinear 2 (KTheory.placeCompletion K w)
local notation "D" => C.datum
local notation "σ" => C.rationalLift
local notation "p" => kpNumberFieldAdelicProjection D
local notation "M" => (D).cocycle.Extension ⧸ kpSplitCentreLift D
local notation "hσ" => WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ 0 C.hc C.ρ C.hJ
  C.s C.hs C.hcoeff C.hTor
local notation "hr" => (by decide : (2 : ℕ) ≠ 0)
local notation "B" => (∀ v : I, (L) (.inr v))
local notation "β₀" => fun w => baseChange K (KTheory.placeCompletion K w) 2
local notation "V" => KTheory.NumberFieldPlace K
local notation "Z" => twistedCentralizer (MonoidHom.id _)
local notation "Q" => fun x : X => LeftQuotient (Z (R x))
local notation "δ" => diagonalMatrixUnits (n := Fin 2) K

/-- One system of measures for all weights and all tests with the specified tail. -/
structure OrbitEvaluationData (S : Finset (FinitePlace K)) (x : X) (η : Measure ((Q) x)) where
  ν : ∀ v : I, Measure (OrbitCoordinate x (.inr v))
  ρ : ∀ v : S, Measure (OrbitCoordinate x (.inl v.val))
  c : ℂ
  infinite : ∀ v : I, InvariantOrbitMeasure x (.inr v) (ν v)
  finite : ∀ v : S, InvariantOrbitMeasure x (.inl v.val) (ρ v)
  eval : JointOrbitEvaluation S hr x η ν ρ c

theorem nonempty_orbitEvaluationData [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (S : Finset (FinitePlace K)) {x : X} (hx : IsRegularSemisimple x)
    (m : TwistedGeometricMeasures Δ (MonoidHom.id _) (R x) μ) :
    Nonempty (OrbitEvaluationData S x m.orbital) := by
  obtain ⟨ν,ρ,c,hν,hν',hρ,hρ',heval⟩ := exists_jointOrbitEvaluation S hr hx m
  exact ⟨ν,ρ,c,fun v => ⟨hν v,hν' v⟩,fun v => ⟨hρ v,hρ' v⟩,heval⟩

variable [MeasurableSpace ℝ≥0ˣ] (α : Measure ℝ≥0ˣ)

variable (C) in
/-- Difference of the weighted global integrals, in linear minus projected order. -/
def orbitWeightDifference (x : X) (hx : IsRegularSemisimple (x ^ n))
    (η : Measure ((Q) x)) (F : H → ℂ) (U : M → ℂ) (W : (Q) x → ℝ) : ℂ :=
  letI := C.topology
  letI := C.group
  (∫ q, (W q : ℂ) * twistedOrbitFunction (MonoidHom.id _) (R x) F q ∂η) -
    ∫ q, (W q : ℂ) * kpTraceProjectedOrbit D σ hσ hr C.levels C.proj 1 x hx (kpTrace_good_power C hx) U q ∂η

/-- Product with a single weighted difference, at infinity or at a selected finite place. -/
def splitOrbitProduct (T : ∀ v : I, MatchingOperator v C he) (a : B → ℂ)
    (f : ∀ v : FinitePlace K, (L) (.inl v) → ℂ)
    (u : ∀ v : FinitePlace K, (C.datum.localCocycle (.inl v)).Extension → ℂ)
    (x : X) (hx : IsRegularSemisimple (x ^ n)) {S : Finset (FinitePlace K)}
    {η : Measure ((Q) x)} (e : OrbitEvaluationData S x η)
    (l : ∀ w : V, OrbitCoordinate x w → ℝ) : I ⊕ S → ℂ :=
  let z := powerOrbitFamily C he x hx
  let a₀ := fun t : ∀ v : I, OrbitCoordinate x (.inr v) => kpJointSplitSource α a
    (fun v => twistedOrbitFunction (MonoidHom.id _) ((β₀) (.inr v) x) id (t v))
  let d₀ := fun t : ∀ v : I, OrbitCoordinate x (.inr v) => jointTransfer T (kpJointSplitSource α a)
    (kpArchAssembly D fun v => kpJointConjugate ((D).localCocycle (.inr v)) ((β₀) (.inr v) x)
      (z (.inr v)) (t v))
  let f₀ := fun v => twistedOrbitFunction (MonoidHom.id _) ((β₀) (.inl v) x) (f v)
  let u₀ := fun v => kpTraceCoverOrbit ((D).localCocycle (.inl v)) ((β₀) (.inl v) x) (z (.inl v)) (u v)
  let p₀ := fun w : S => finiteOrbitFactor x w.val (e.ρ w) (f₀ w.val)
  Sum.elim (fun v : I =>
    (infiniteOrbitFactor x e.ν (fun q => (l (.inr v) (q v) : ℂ) * a₀ q) -
      infiniteOrbitFactor (x ^ n) e.ν (fun q => (l (.inr v) (q v) : ℂ) * d₀ q)) *
      (∏ w : S, p₀ w) * e.c) (fun v : S =>
    infiniteOrbitFactor x e.ν a₀ *
      ((finiteOrbitFactor x v.val (e.ρ v) (fun q => (l (.inl v.val) q : ℂ) * f₀ v.val q) -
        finiteOrbitFactor (x ^ n) v.val (e.ρ v) (fun q => (l (.inl v.val) q : ℂ) * u₀ v.val q)) *
        ∏ w ∈ Finset.univ.erase v, p₀ w) * e.c)

variable [BorelSpace ℝ≥0ˣ] [IsLocallyFiniteMeasure α]
attribute [local irreducible] family
local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of K)
open _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj
private local instance : IsAffine (GLG).X.left := GroupScheme.GeneralLinear.isAffine_groupScheme (Fin 2) _
private local instance : Smooth (GLG).X.hom := GroupScheme.GeneralLinear.smoothStatement (Fin 2) _
variable {P : Subgroup (AdelicGroupPoints K (GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of K)))}
  (hK : IsIwasawaCompact (Standard.parabolicHom (family K 2).i (family K 2).ν ∅) P)
  (hρ : Function.Bijective (restrictToTorus K (family K 2).i (family K 2).ν ∅))
  (hmax : IsMaximalCompactSubgroup K (GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of K)) P)

/-- All the individual height contributions on a regular power orbit admit a common
local evaluation, for every sufficiently large set of selected finite places. -/
theorem orbitWeightDifference_eq_splitOrbitProduct {T : ∀ v : I, MatchingOperator v C he}
    {a : B → ℂ} {f : ∀ v : FinitePlace K, (L) (.inl v) → ℂ}
    {u : ∀ v : FinitePlace K, (C.datum.localCocycle (.inl v)).Extension → ℂ}
    {F : H → ℂ} {U : M → ℂ} (h : kpJointSplitPair α T a f u F U)
    (hT : ∀ v, MatchesSplitScalar (T v)) (s : RegularSplitPair K)
    (hx : IsRegularSemisimple (δ s.val ^ n)) :
    ∃ S₀ : Finset (FinitePlace K), ∀ S, S₀ ⊆ S →
      ∀ {μ₀ : Measure ((Q) (δ s.val))} (e : OrbitEvaluationData S (δ s.val) μ₀)
        (t : AdelicGroupPoints K GLG) (i : I ⊕ S),
        orbitWeightDifference C (δ s.val) hx μ₀ F U
          (linearOrbitWeight K hK hρ hmax t (kpJointPlaces S i) s) =
        splitOrbitProduct α T a f u (δ s.val) hx e (fun w => localOrbitWeight K hK hρ hmax t w s) i := by
  obtain ⟨S₀,hS₀⟩ := splitPowerComparison_of_pair α h hT (δ s.val) hx
  refine ⟨S₀, fun S hS μ₀ e t i => ?_⟩
  have hc := hS₀ S hS
  unfold SplitPowerComparison JointPowerComparison at hc
  have hw (w : V) : OrbitWeightAt hr (δ s.val) w (linearOrbitWeight K hK hρ hmax t w s)
      (localOrbitWeight K hK hρ hmax t w s) := linearOrbitWeight_normSplit K hK hρ hmax t w s
  cases i with
  | inl v => exact hc.infinite_difference e.eval e.finite v (hw (.inr v))
  | inr v => exact hc.finite_difference e.eval e.infinite e.finite v (hw (.inl v.val))

end Langlands.KazhdanPatterson.RankTwoMoments

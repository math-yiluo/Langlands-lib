import Langlands.Covering.KazhdanPatterson.KPCompletionStarReduction
import Langlands.Covering.KazhdanPatterson.KPDiscreteTraceFamily

/-! # Local data for summable product comparisons -/

noncomputable section
namespace Langlands.KazhdanPatterson

open MeasureTheory JacquetLanglands HarmonicAnalysis
open NormalizedTwoCocycle.Extension (projection)
open GeneralLinear.Iwasawa (diagonalUnits)
open Classification (HasScalarCharacter)
attribute [local instance] trivialCoefficientAction

/-- A free place of a trace comparison, with the linear representation fixed. -/
structure KPTracePlace (r n : ℕ) [NeZero n] (c : ℤ) where
  F : Type
  [field : Field F]
  [valuative : ValuativeRel F]
  [top : TopologicalSpace F]
  [localField : IsNonarchimedeanLocalField F]
  [charZero : CharZero F]
  [roots : Fintype (rootsOfUnity n F)]
  hn : (n : F) ≠ 0
  hζ : (primitiveRoots n F).Nonempty
  H : Fˣ →* Fˣ →* rootsOfUnity n F
  hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹
  hc : (typeASteinbergProjection (r+1) F).ker ≤ Subgroup.center (TypeASteinbergGroup (r+1) F)
  ψ : (typeASteinbergProjection (r+1) F).ker →* rootsOfUnity n F
  hψ : ∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y
  D : LocalSplitData (projection ((steinbergKPCocycle hc ψ n hn (fun a => Subtype.ext a.property) H 0).pointwiseMul
    (determinantTwist H c)))
  ε : FaithfulCoefficientCharacter (rootsOfUnity n F)
  π : SmoothRep.{0,0,0} ℂ (GeneralLinear (r+1) F)
  hs : IsSquareIntegrable π.representation
  hi : π.representation.IsIrreducible
  ω : Fˣ →* ℂˣ
  hact : HasScalarCharacter π.representation GeneralLinear.scalar ω
  hω : ∀ z : rootsOfUnity n F, ω z.val = 1

namespace KPTracePlace
attribute [scoped instance] field valuative top localField charZero roots
variable {r n : ℕ} [NeZero n] {c : ℤ} (p : KPTracePlace r n c)

abbrev K := steinbergKPCocycle p.hc p.ψ n p.hn (fun a => Subtype.ext a.property) p.H 0
abbrev G := p.K.pointwiseMul (determinantTwist p.H c)
abbrev Lin := GeneralLinear (r+1) p.F
abbrev E := p.G.Extension

theorem diagonal (t u : Fin (r+1) → p.Fˣ) :
    p.G (diagonalUnits t, diagonalUnits u) = torusPairing p.H c t u := by
  have hskew (x y : p.Fˣ) : p.H⁻¹ x y * p.H⁻¹ y x = 1 := by
    simp only [MonoidHom.inv_apply, hilbertParameter_skew p.hζ p.hH x y, inv_inv, inv_mul_cancel]
  have hK : p.K (diagonalUnits t, diagonalUnits u) = torusPairing p.H 0 t u :=
    steinbergKPCocycle_diagonal p.hc p.ψ n p.hn (fun a => Subtype.ext a.property) p.H 0
      (fun _ => p.hψ _) hskew t u
  rw [G, CentralTwoCocycle.pointwiseMul_apply, hK, determinantTwist_apply,
    determinant_diagonalUnits, determinant_diagonalUnits, torusPairing_apply,
    zpow_zero, mul_one, torusPairing_apply]
  rfl

scoped instance : T2Space p.F := LocalFieldTopology.t2Space p.F
scoped instance : T2Space p.Lin := LocalFieldTopology.generalLinear_t2Space p.F _
scoped instance : LocallyCompactSpace p.Lin := LocalFieldTopology.generalLinear_locallyCompactSpace p.F _
scoped instance : TotallyDisconnectedSpace p.Lin := LocalFieldTopology.generalLinear_totallyDisconnectedSpace p.F _
scoped instance : SecondCountableTopology p.Lin := LocalFieldTopology.generalLinear_secondCountableTopology p.F _
scoped instance : TopologicalSpace p.E := p.D.topology
scoped instance : IsTopologicalGroup p.E := p.D.isTopologicalGroup
scoped instance : T2Space p.E := p.D.t2Space
scoped instance : LocallyCompactSpace p.E := p.D.locallyCompactSpace
scoped instance : TotallyDisconnectedSpace p.E := p.D.totallyDisconnectedSpace
abbrev Q := p.E ⧸ Subgroup.center p.E
scoped instance : MeasurableSpace p.Lin := borel _
scoped instance : BorelSpace p.Lin := ⟨rfl⟩
scoped instance : MeasurableSpace p.E := borel _
scoped instance : BorelSpace p.E := ⟨rfl⟩
scoped instance : MeasurableSpace p.Q := borel _
scoped instance : BorelSpace p.Q := ⟨rfl⟩
scoped instance : MeasurableSpace p.Fˣ := borel _
scoped instance : BorelSpace p.Fˣ := ⟨rfl⟩
scoped instance : MeasurableSpace (Subgroup.center p.E) := borel _
scoped instance : BorelSpace (Subgroup.center p.E) := ⟨rfl⟩

abbrev ν : Measure p.E := Measure.haar
abbrev μ : Measure p.Lin := (kpLocalSheetMeasure p.D p.ν).choose
scoped instance : p.μ.IsHaarMeasure := (kpLocalSheetMeasure p.D p.ν).choose_spec.1
abbrev μZ : Measure p.Fˣ := Measure.haar
abbrev νZ : Measure (Subgroup.center p.E) :=
  (kpRegularStarPullbackTest (Nat.succ_pos r) p.hn p.hζ p.K p.H c p.hH p.diagonal p.D p.μZ).choose
scoped instance : p.νZ.IsHaarMeasure :=
  (kpRegularStarPullbackTest (Nat.succ_pos r) p.hn p.hζ p.K p.H c p.hH p.diagonal p.D p.μZ).choose_spec.1
abbrev η : Measure p.Q := Measure.haar

/-- One genuine local constituent of the comparison. -/
structure Term where
  L : KPGenuineSmoothRep.{0,0} p.G p.D.topology p.ε
  ha : L.obj.IsAdmissible
  hi : L.obj.IsIrreducible
  χ : UnitaryCentralCharacter L.obj.representation

abbrev Test := SchwartzBruhat p.Lin × SchwartzBruhat p.E

def Matches (x : p.Test) : Prop := ∀ ω : p.Fˣ →* ℂˣ, IsOpen (ω.ker : Set p.Fˣ) →
  AreKPCentralAverageMatching p.hn p.K p.H c p.ε p.μZ p.νZ ω x.1 x.2

abbrev Star := {x : p.Test //
  (∀ y, x.2 y ≠ 0 → y ∈ determinantPowerPreimage p.G n ∧ IsRegularSemisimple (projection p.G y)) ∧
  ∀ z, x.1 z = kpStarPullback p.hn p.K p.H c p.ε x.2 z}

theorem matches_star (x : p.Star) : p.Matches x.val := by
  obtain ⟨f, hf, h⟩ := (kpRegularStarPullbackTest (Nat.succ_pos r) p.hn p.hζ p.K p.H c p.hH
    p.diagonal p.D p.μZ).choose_spec.2 p.ε x.val.2 x.property.1
  have he : f = x.val.1 := by ext z; rw [hf, x.property.2]
  rw [he] at h
  exact h

def factor : ℂ := (LocalField.residueNormalizedAbsoluteValue p.F (n : p.F) : ℂ) ^ (r+1) *
  ((kpCharacterLiftConstant p.F (r+1) n c)⁻¹ : ℂ)

def linear (x : p.Test) : ℂ := p.factor * Character.distribution p.μ p.π.representation p.hs.isAdmissible x.1

def cover (a : p.Term) (x : p.Test) : ℂ := Character.distribution p.ν a.L.obj.representation a.ha x.2

def Discrete (a : p.Term) : Prop := a.L.obj.IsSquareIntegrableModuloCenter p.η

theorem rangeNorm {ι : Type} (a : ι → p.Term) (hd : ∀ i, p.Discrete (a i))
    (he : ∀ i j, (a i).χ.character = (a j).χ.character) :
    KPTraceRangeNorm (fun i (x : p.Star) => p.cover (a i) x.val) (fun x => p.linear x.val) := by
  intro fi
  exact @kpStarTraceNorm p.F _ _ _ _ _ n _ _ p.hζ p.hn (fun z => Subtype.ext z.property) p.H p.hH
    (r+1) (Nat.succ_pos r) c p.hc p.ψ p.hψ p.D p.ε p.μ _ p.ν _
    (kpLocalSheetMeasure p.D p.ν).choose_spec.2 p.η _ _ _ _ p.π.representation p.hs p.hi p.ω p.hact p.hω
    ι (fun i => (a i).L) (fun i => (a i).ha) (fun i => (a i).hi) hd (fun i => (a i).χ) he fi

variable {V ι : Type} [Fintype V] (P : V → KPTracePlace r n c) (a : ι → ∀ v, (P v).Term)

/-- Normalized summable comparison on simultaneously matching pairs. -/
def Comparison : Prop :=
  ∀ x : ∀ v, (P v).Test, (∀ v, (P v).Matches (x v)) →
    HasSum (fun i => ∏ v, (P v).cover (a i v) (x v)) (∏ v, (P v).linear (x v))

set_option maxHeartbeats 3000000 in
theorem Comparison.discrete (h : Comparison P a) :
    Finite ι ∧ ∀ i v, (P v).Discrete (a i v) := by
  refine kpDiscreteTraceFamily V (fun v => (P v).F) r n (fun v => (P v).hn) (fun v => (P v).hζ)
    (fun v => (P v).K) (fun v => (P v).H) c (fun v => (P v).hH) (fun v => (P v).diagonal)
    (fun v => (P v).D) (fun v => (P v).μZ) (fun v => (P v).νZ) (fun v => (P v).ε)
    (fun v => (P v).μ) (fun v => (P v).ν) (fun v => (P v).π) (fun v => (P v).hs)
    (fun v => (P v).hi) ι (fun i v => (a i v).L) (fun i v => (a i v).ha)
    (fun i v => (a i v).hi) (fun i v => ⟨(a i v).χ⟩) (∏ v, (P v).factor) ?_ (fun v => (P v).η)
  intro f ft hm
  have hh := h (fun v => (f v, ft v)) hm
  unfold linear at hh
  rw [Finset.prod_mul_distrib] at hh
  exact hh

theorem Comparison.star [Fintype ι] (h : Comparison P a) (x : ∀ v, (P v).Star) :
    ∑ i, ∏ v, (P v).cover (a i v) (x v).val = ∏ v, (P v).linear (x v).val :=
  (hasSum_fintype _).unique (h (fun v => (x v).val) (fun v => (P v).matches_star (x v)))

/-- The two lists of covering representations at an auxiliary place. -/
def both {S : Type} (B : Option V → KPTracePlace r n c)
    (b : S → ∀ v, (B (some v)).Term) (u : ι → ∀ v, (B v).Term) (v : V) : S ⊕ ι → (B (some v)).Term :=
  Sum.elim (fun s => b s v) (fun i => u i (some v))

/-- Paired summable comparisons suffice for the finite product input at the omitted place. -/
def PairedComparisonStatement : Prop :=
  ∀ {r n : ℕ} [NeZero n] {c : ℤ} {V S ι : Type} [Fintype V] (B : Option V → KPTracePlace r n c)
    (b : S → ∀ v, (B (some v)).Term) (u : ι → ∀ v, (B v).Term),
    Comparison (fun v => B (some v)) b → Comparison B u →
    (∀ v i j, (both B b u v i).χ.character = (both B b u v j).χ.character) →
    (∀ i j, (u i none).χ.character = (u j none).χ.character) →
    let w := B none
    HasKPStarTraceProducts w.hn w.K w.H c w.D w.ε w.π.representation w.hs.isAdmissible

set_option maxHeartbeats 2400000 in
theorem pairedComparison : PairedComparisonStatement := by
  intro r n _ c V S ι _ B b u hb hu he hew w
  obtain ⟨fs, ds⟩ := Comparison.discrete _ b hb
  obtain ⟨fi, di⟩ := Comparison.discrete _ u hu
  let := Fintype.ofFinite S
  let := Fintype.ofFinite ι
  refine ⟨w.μ, w.ν, inferInstance, inferInstance, (kpLocalSheetMeasure w.D w.ν).choose_spec.2,
    ι, inferInstance, fun i => (u i none).L, fun i => (u i none).ha, fun i => (u i none).χ,
    fun i => (u i none).hi, hew, V, S, inferInstance, inferInstance, fun v => (B (some v)).Star,
    fun v i x => (B (some v)).cover (both B b u v i) x.val,
    fun v x => (B (some v)).linear x.val, ?_, Comparison.star _ b hb, ?_⟩
  · intro v fi
    refine @rangeNorm r n _ c (B (some v)) (S ⊕ ι) (both B b u v) ?_ (he v) fi
    rintro (s | i)
    · exact ds s v
    · exact di i (some v)
  · intro f ft hft hf x
    let y : ∀ v, (B v).Star
      | none => ⟨(f, ft), hft, hf⟩
      | some v => x v
    have eq := Comparison.star B u hu y
    simp only [Fintype.prod_option] at eq
    exact eq

end KPTracePlace
end Langlands.KazhdanPatterson

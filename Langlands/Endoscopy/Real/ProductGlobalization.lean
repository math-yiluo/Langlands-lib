import Langlands.Endoscopy.Parameter.GlobalGL
import Langlands.Endoscopy.Real.LocalFormProduct
import Langlands.Endoscopy.GLTwist
import Langlands.Weil.Archimedean
import Langlands.Global.Adelic
import Langlands.Global.CompletionPadic
import Langlands.LocalFactor.RankOne
import Langlands.ClassFieldTheory.Local.WeilReciprocityStatement
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Langlands.Endoscopy.Classical.EvenOrthogonal
import Langlands.Endoscopy.Classical.SplitBC

/-! # A common real parameter for two product globalizations -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization

open Parameter Parameter.GlobalGL Weil.Archimedean Global Global.CompletionPadic
  LocalFactor.RankOne

universe u v w

/-- Simple real standard summands. A line is specified by its value on `j`. -/
inductive Kind where
  | line (sign : ℤˣ)
  | orthogonal
  | symplectic
  deriving DecidableEq

def Kind.rank : Kind → ℕ+
  | .line _ => 1
  | _ => 2

def Kind.detSign : Kind → ℤˣ
  | .line ε => ε
  | .orthogonal => -1
  | .symplectic => 1

/-- The coordinate is twice Arthur's positive half-integer, zero on a line. -/
def Kind.Weight : Kind → ℕ → Prop
  | .line _, k => k = 0
  | .orthogonal, k => 0 < k ∧ Even k
  | .symplectic, k => Odd k

/-- Ordered constituents for the construction. Parameter equality will forget their order. -/
structure Shape where
  r : ℕ
  kind : Fin r → Kind
  hasS : ∃ i, kind i = .symplectic
  hasO : ∃ i, kind i ≠ .symplectic

abbrev Shape.I (s : Shape) := Fin s.r
abbrev Shape.rank (s : Shape) (i : s.I) := (s.kind i).rank

def Shape.NS (s : Shape) : ℕ := ∑ i, if s.kind i = .symplectic then 2 else 0
def Shape.NO (s : Shape) : ℕ := ∑ i, if s.kind i = .symplectic then 0 else (s.rank i : ℕ)
def Shape.N (s : Shape) := s.NS + s.NO
def Shape.eta (s : Shape) := ∏ i, (s.kind i).detSign

/-- Arthur's quasi-split real form with discrete series. In odd orthogonal standard
   dimension the sign instead specifies the embedding of the symplectic group. -/
def Shape.DiscreteSeries (s : Shape) : Prop :=
  Even s.NO → s.eta = (-1 : ℤˣ) ^ (s.NO / 2)

/-- Pinned ambient automorphism for the ordinary coefficient field. -/
abbrev Shape.twist (s : Shape) (F : Type*) [Field F] :=
  glTwist (1 : F ≃ₐ[F] F) s.N (one_mul _)

variable {s : Shape}

abbrev Rows (s : Shape) (C : ℕ+ → Type u) := ∀ i : s.I, C (s.rank i)

def assemble {C : ℕ+ → Type u} (a : Rows s C) : FormalSum C :=
  Finset.univ.val.map fun i : s.I => ⟨s.rank i, a i, 1⟩

abbrev RealLabels := LocalLabel .archimedean RealWeil
abbrev RealSum := FormalSum RealLabels

/-- A representative with the specified actions on `ℂˣ` and on `j`. -/
def Model (c : Kind) (k : ℕ) : RealLabels c.rank → Prop :=
  match c with
  | .line ε => fun x => ∃ ρ : LRep .archimedean RealWeil 1, lClassOf ρ = x ∧
      (∀ z, ρ.val (RealWeil.ofComplex z) = 1) ∧
      (ρ.val RealWeil.j).val 0 0 = ((ε : ℤ) : ℂ)
  | .orthogonal | .symplectic => fun x =>
      ∃ ρ : LRep .archimedean RealWeil 2, lClassOf ρ = x ∧
        (∀ z : ℂˣ, let t := ((z : ℂ) / (‖(z : ℂ)‖ : ℂ)) ^ k
                   (ρ.val (RealWeil.ofComplex z)).val = !![t, 0; 0, t⁻¹]) ∧
        (ρ.val RealWeil.j).val = !![0, 1; (-1 : ℂ) ^ k, 0]

/-- Image in the marked datum and central character of the discrete packet.
The standard sums index classes modulo the full orthogonal action. -/
structure RealData (s : Shape) where
  Z : Type w
  [groupZ : CommGroup Z]
  inImage : RealSum → Prop
  centre : RealSum → Z →* ℂˣ

attribute [instance] RealData.groupZ

/-- The common real target is in standard coordinates. No orientation of a special
orthogonal lift is included. -/
structure Discrete (D : RealData s) (x : RealSum) (k : s.I → ℕ) : Prop where
  series : s.DiscreteSeries
  image : D.inImage x
  generic : Generic x
  degree_eq : degree x = s.N
  distinct : x.Nodup
  weights : ∀ i, (s.kind i).Weight (k i)
  realization : ∃ a : Rows s RealLabels, x = assemble a ∧ ∀ i, Model (s.kind i) (k i) (a i)

/-- The lower bound is in the original units, including differences across summands. -/
def Separated (s : Shape) (B : ℕ) (k : s.I → ℕ) : Prop :=
  (∀ i, s.rank i = 2 → 2 * B < k i) ∧
  ∀ i j, i ≠ j → s.rank i = 2 → s.rank j = 2 →
    2 * B + k i < k j ∨ 2 * B + k j < k i

/-- Identification is asserted only for discrete classes in the same marked image. -/
def IdentificationStatement {s : Shape} (D : RealData s) : Prop :=
  ∀ (x y : RealSum) (k : s.I → ℕ), Discrete D x k → Discrete D y k →
    D.centre x = D.centre y → x = y

/-- Fixed data before choosing either field or the common scale. -/
structure Problem {s : Shape} (D : RealData s) where
  phi : RealSum
  initial : s.I → ℕ
  atDistinguished : Discrete D phi initial
  mu : s.I → ℕ
  base : ∃ x, Discrete D x mu
  regular : Separated s 0 mu
  bound : ℕ
  auxiliaryCharacter : D.Z →* ℂˣ

variable {D : RealData s}

def Problem.scaled (P : Problem D) (n : ℕ) (i : s.I) : ℕ := n * P.mu i

variable {K : Type u} [Field K] [NumberField K] [NumberField.IsTotallyReal K]

abbrev Away (u : InfinitePlace K) := {v : InfinitePlace K // v ≠ u}

/-- The auxiliary index in `LocalFormFamily` has exactly the degree minus one elements. -/
theorem card_away (u : InfinitePlace K) : Fintype.card (Away u) = Module.finrank ℚ K - 1 := by
  change Fintype.card {v : NumberField.InfinitePlace K // ¬ v = u} = _
  rw [Fintype.card_subtype_compl (fun v => v = u), Fintype.card_subtype_eq,
    NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
    NumberField.IsTotallyReal.nrComplexPlaces_eq_zero, Nat.add_zero,
    NumberField.IsTotallyReal.finrank]

abbrev realChart (v : InfinitePlace K) : v.Completion ≃+* ℝ :=
  NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal (NumberField.IsTotallyReal.isReal v)

/-- Coordinate identifications on the split factors. -/
structure SplitChart (v : InfinitePlace K) (b : SplitBC.Family) (p : ℕ) where
  iso : SplitBC.points b p v.Completion ≃* SplitBC.points b p ℝ
  entries : ∀ g i j, (iso g).val.val i j = realChart v (g.val.val i j)

/-- Conjugation by the change of scale on the trace-zero direction of the binary plane. -/
structure EvenChart (v : InfinitePlace K) (m : ℕ) (δ : Kˣ) (e : ℝˣ) where
  scale : ℝˣ
  square : scale ^ 2 * e = Units.map (realChart v).toMonoidHom
    (Units.map (algebraMap K v.Completion).toMonoidHom δ)
  iso : EvenOrthogonal.special m (Units.map (algebraMap K v.Completion).toMonoidHom δ) ≃*
    EvenOrthogonal.special m e
  entries : ∀ g i j,
    let a := fun l : EvenOrthogonal.Index m => if l = .inr none then (scale : ℝ) else 1
    EvenOrthogonal.matrix (iso g).val i j * a j =
      a i * realChart v (EvenOrthogonal.matrix g.val i j)

/-- The split odd SO factor and either split Sp or quasi-split even SO. -/
structure RealIdentification (s : Shape) (δ : Kˣ) (v : InfinitePlace K) where
  symplecticSide : SplitChart v .oddSO (s.NS / 2)
  odd : Odd s.NO → SplitChart v .sp (s.NO / 2)
  even : Even s.NO → EvenChart v (s.NO / 2 - 1) δ (if s.eta = 1 then 1 else -1)

/-- Tests of the diagonal centre in the constituent constructions. A tuple gives the
real images in circle coordinates, oriented separately at each place. The finite
factor is one in the spherical prescription. -/
structure CentralTests (s : Shape) (K : Type u) [Field K] [NumberField K] where
  test : s.I → Subgroup (InfinitePlace K → ℂˣ)
  finite : ∀ i, Finite (test i)
  circle : ∀ i (z : test i) v, ‖(z.val v : ℂ)‖ = 1
  trivial : ∀ i, s.kind i ≠ .orthogonal → test i = ⊥
  minusOne : ∀ i, s.kind i = .orthogonal → (fun _ => (-1 : ℂˣ)) ∈ test i
  finitePart : ∀ i, test i →* ℂˣ

def CentralTests.Spherical (T : CentralTests s K) : Prop := ∀ i, T.finitePart i = 1

/-- Central compatibility for the simple summands. Only compact SO₂ has nontrivial
centre among the positive-rank groups of the real simple summands here. -/
def Balanced (P : Problem D) (u : InfinitePlace K) (T : CentralTests s K) (n : ℕ) : Prop :=
  ∀ i (z : T.test i), T.finitePart i z * z.val u ^ (P.initial i / 2) *
    (∏ v : Away u, z.val v.val ^ (P.scaled n i / 2)) = 1

/-- The chosen product character must actually occur at the scaled infinitesimal
character. Weight parity matters even before the global central tests. -/
def Admissible (P : Problem D) (u : InfinitePlace K) (T : CentralTests s K) (n : ℕ) : Prop :=
  0 < n ∧ Separated s P.bound (P.scaled n) ∧ Balanced P u T n ∧
    ∃ x, Discrete D x (P.scaled n) ∧ D.centre x = P.auxiliaryCharacter

abbrev WeilAt (v : FinitePlace K) := Weil.Local.localWeilGroup (padicField v)
abbrev RecAt (v : FinitePlace K) := ReciprocityCandidate (padicField v)

/-- Invert the geometric abelian coordinate. With geometric reciprocity as in `Setting`,
an arithmetic Frobenius lift then maps to an element of valuation one. -/
def artin (v : FinitePlace K) (e : RecAt v) (w : WeilAt v) : (FiniteCompletion K v)ˣ :=
  (reciprocityUnits (padicField v) e w)⁻¹

abbrev Quasi (v : FinitePlace K) := (FiniteCompletion K v)ˣ →ₜ* ℂˣ

def Unramified {v : FinitePlace K} (χ : Quasi v) : Prop :=
  ∀ a : (v.adicCompletionIntegers K)ˣ,
    χ (Units.map (v.adicCompletionIntegers K).subtype.toMonoidHom a) = 1

/-- Automorphic realization and endoscopic images are separate from the formal
component maps. `realizes` tests a label with its entire supplied localization. -/
structure Setting (s : Shape) (K : Type u) [Field K] [NumberField K] where
  C : CuspidalData.{v}
  infinity : InfinitePlace K → Components C .archimedean RealWeil
  finite : ∀ v : FinitePlace K, Components C .nonarchimedean (WeilAt v)
  recMap : ∀ v : FinitePlace K, RecAt v
  geometric : ∀ v, LocalClassField.GeometricWeilReciprocityRelation
    (padicField v) (padicField v).canonicalTopologicalData (recMap v)
  realizes : ∀ m, C.Class m → (InfinitePlace K → RealLabels m) →
    (∀ v : FinitePlace K, LocalLabel .nonarchimedean (WeilAt v) m) → Prop
  simpleImage : ∀ i : s.I, (IdeleClasses K →ₜ* ℂˣ) → C.Class (s.rank i) → Prop
  productImage : Kˣ → (IdeleClasses K →ₜ* ℂˣ) → FormalSum C.Class → Prop
  finiteImage : ∀ v : FinitePlace K, Kˣ → Quasi v →
    FormalSum (LocalLabel .nonarchimedean (WeilAt v)) → Prop
  realizesTests : InfinitePlace K → CentralTests s K → Rows s C.Class → Prop

/-- A field-dependent choice of the global datum and of the simple generic summands.
The product of the determinants gives the discriminant or embedding character. -/
structure Lift (H : Setting s K) where
  delta : Kˣ
  det : s.I → IdeleClasses K →ₜ* ℂˣ
  row : Rows s H.C.Class
  exceptional : Finset (FinitePlace K)
  chart : ∀ v : InfinitePlace K, RealIdentification s delta v

variable {H : Setting s K}

def Lift.sum (g : Lift H) : FormalSum H.C.Class := assemble g.row

def Lift.eta (g : Lift H) : IdeleClasses K →ₜ* ℂˣ := ∏ i, g.det i

def Lift.atReal (g : Lift H) (v : InfinitePlace K) : RealSum :=
  localize (H.infinity v) g.sum

def Lift.atFinite (g : Lift H) (v : FinitePlace K) := localize (H.finite v) g.sum

/-- Each constituent is diagonal in a suitable basis on the entire Weil–Deligne
source. The bound counts occurrences indexed by a block and a coordinate. -/
def FiniteCondition (g : Lift H) (v : FinitePlace K) : Prop :=
  ∃ χ : ∀ i : s.I, Fin (s.rank i) → Quasi v,
    (∀ i, ∃ ρ : LRep .nonarchimedean (WeilAt v) (s.rank i),
      lClassOf ρ = H.finite v _ (g.row i) ∧
      (∀ (w : WeilAt v) (d : SL₂), (ρ.val (w, d)).val =
        Matrix.diagonal fun j => (χ i j (artin v (H.recMap v) w) : ℂ)) ∧
      ∀ x, g.det i (finiteClassInclusion K v x) = ∏ j, χ i j x) ∧
    {a : (i : s.I) × Fin (s.rank i) | ¬ Unramified (χ a.1 a.2)}.Subsingleton ∧
    (v ∉ g.exceptional → ∀ i j, Unramified (χ i j))

/-- The marked character including the embedding twist, tested on the completion. -/
def RealDeterminants (g : Lift H) (v : InfinitePlace K) : Prop :=
  ∀ i (x : v.Completionˣ), g.det i (infiniteClassInclusion K v x) =
    if realChart v x.val < 0 then (if (s.kind i).detSign = 1 then 1 else -1) else 1

/-- Specialization of the ordered simple components, before forgetting order. -/
def AtWeights (g : Lift H) (v : InfinitePlace K) (k : s.I → ℕ) : Prop :=
  ∀ i, Model (s.kind i) (k i) (H.infinity v _ (g.row i))

/-- The part of Arthur 6.3.1 used in the prescription, with the extra common
infinitesimal and central data, before identifying the auxiliary classes. -/
structure Prescribed (P : Problem D) (u : InfinitePlace K) (T : CentralTests s K)
    (n : ℕ) (g : Lift H) : Prop where
  smaller : ∀ i, (s.rank i : ℕ) < s.N
  automorphic : ∀ i, H.realizes _ (g.row i) (fun v => H.infinity v _ (g.row i))
    (fun v => H.finite v _ (g.row i))
  simple : ∀ i, H.simpleImage i (g.det i) (g.row i)
  quadratic : ∀ i, g.det i ^ 2 = 1
  symplectic : ∀ i, s.kind i = .symplectic → g.det i = 1
  image : H.productImage g.delta g.eta g.sum
  binary : s.NO = 2 → g.eta ≠ 1
  degree_eq : degree g.sum = s.N
  generic : Generic g.sum
  elliptic : Elliptic H.C g.sum
  centralTests : H.realizesTests u T g.row
  finiteImage : ∀ v, H.finiteImage v g.delta (g.eta.comp (finiteClassInclusion K v)) (g.atFinite v)
  finite : ∀ v, FiniteCondition g v
  realForms : ∀ v, RealDeterminants g v
  specializes : g.atReal u = P.phi
  components : AtWeights g u P.initial
  auxiliary : ∀ v : Away u, Discrete D (g.atReal v.val) (P.scaled n) ∧
    AtWeights g v.val (P.scaled n) ∧ D.centre (g.atReal v.val) = P.auxiliaryCharacter

/-- Prescription at every sufficiently large admissible scale in a fixed field. -/
def SingleFieldStatement {s : Shape} {D : RealData s} (P : Problem D)
    {K : Type u} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    (u : InfinitePlace K) (H : Setting s K) (T : CentralTests s K) : Prop :=
  1 < Module.finrank ℚ K → ∃ B : ℕ, ∀ n ≥ B, Admissible P u T n →
    ∃ g : Lift H, Prescribed P u T n g

universe u' v'

/-- Compatibility must hold along an unbounded *common* set of scales. -/
def CommonScales {s : Shape} {D : RealData s} (P : Problem D)
    {K : Type u} [Field K] [NumberField K] (u : InfinitePlace K) (T : CentralTests s K)
    {L : Type u'} [Field L] [NumberField L] (t : InfinitePlace L) (U : CentralTests s L) : Prop :=
  ∀ B : ℕ, ∃ n ≥ B, Admissible P u T n ∧ Admissible P t U n

/-- Simultaneous existence for the specified fields and places. The common value
is a single standard class in the fixed real image. -/
def Synchronized {s : Shape} {D : RealData s} (P : Problem D) (d : ℕ)
    {K : Type u} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    (u : InfinitePlace K) (H : Setting s K) (T : CentralTests s K)
    {L : Type u'} [Field L] [NumberField L] [NumberField.IsTotallyReal L]
    (t : InfinitePlace L) (J : Setting s L) (U : CentralTests s L) : Prop :=
  1 < d ∧ Module.finrank ℚ K = d ∧ Module.finrank ℚ L = d + 1 ∧
  Fintype.card (Away u) = d - 1 ∧ Fintype.card (Away t) = d ∧
  Fintype.card (Away t) = Fintype.card (Away u) + 1 ∧
  ∃ (n : ℕ) (gen : RealSum) (g : Lift H) (h : Lift J),
    Admissible P u T n ∧ Admissible P t U n ∧
    Discrete D gen (P.scaled n) ∧ D.centre gen = P.auxiliaryCharacter ∧
    Prescribed P u T n g ∧ Prescribed P t U n h ∧
    (∀ v : Away u, g.atReal v.val = gen) ∧ (∀ v : Away t, h.atReal v.val = gen)

/-- Conditional globalization step (♭) in the proof of AGIKMS Lemma E.3.1. -/
def SynchronizationStatement : Prop :=
  ∀ {s : Shape} {D : RealData.{w} s} (P : Problem D) (d : ℕ), 1 < d →
    ∀ {K : Type u} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
      (u : InfinitePlace K) (H : Setting.{u,v} s K) (T : CentralTests s K)
      {L : Type u'} [Field L] [NumberField L] [NumberField.IsTotallyReal L]
      (t : InfinitePlace L) (J : Setting.{u',v'} s L) (U : CentralTests s L),
    Module.finrank ℚ K = d → Module.finrank ℚ L = d + 1 →
    IdentificationStatement D → CommonScales P u T t U →
    SingleFieldStatement P u H T → SingleFieldStatement P t J U →
    Synchronized P d u H T t J U

/-- The place counts needed for the product comparison, for any two retained
finite sets and any forms on those indices. -/
example {L : Type u'} [Field L] [NumberField L] [NumberField.IsTotallyReal L]
    (d : ℕ) (hd : 1 < d) (hK : Module.finrank ℚ K = d) (hL : Module.finrank ℚ L = d + 1)
    (u : InfinitePlace K) (t : InfinitePlace L)
    (S : Finset (FinitePlace K)) (S' : Finset (FinitePlace L))
    (_F : LocalFormFamily (Away u) S) (_F' : LocalFormFamily (Away t) S') :
    Fintype.card (Away t) = Fintype.card (Away u) + 1 := by
  rw [card_away, card_away, hK, hL]
  omega

/-- At the trivial auxiliary character of (♭), combine the two cutoffs and obtain
prescriptions at one positive scale. Identification is a separate step. -/
example {L : Type u'} [Field L] [NumberField L] [NumberField.IsTotallyReal L]
    (P : Problem D) (hχ : P.auxiliaryCharacter = 1)
    (u : InfinitePlace K) (T : CentralTests s K)
    (t : InfinitePlace L) (J : Setting s L) (U : CentralTests s L)
    (hK : 1 < Module.finrank ℚ K) (hL : 1 < Module.finrank ℚ L)
    (h : CommonScales P u T t U) (a : SingleFieldStatement P u H T)
    (b : SingleFieldStatement P t J U) :
    ∃ (n : ℕ) (g : Lift H) (f : Lift J), 0 < n ∧
      Prescribed P u T n g ∧ Prescribed P t U n f ∧
      (∀ v : Away u, D.centre (g.atReal v.val) = 1) ∧
      (∀ v : Away t, D.centre (f.atReal v.val) = 1) := by
  obtain ⟨B, ha⟩ := a hK
  obtain ⟨C, hb⟩ := b hL
  obtain ⟨n, hn, hu, ht⟩ := h (max B C)
  obtain ⟨g, hg⟩ := ha n ((le_max_left _ _).trans hn) hu
  obtain ⟨f, hf⟩ := hb n ((le_max_right _ _).trans hn) ht
  exact ⟨n, g, f, hu.1, hg, hf, fun v => (hg.auxiliary v).2.2.trans hχ,
    fun v => (hf.auxiliary v).2.2.trans hχ⟩

end Langlands.Endoscopy.Real.ProductGlobalization

import Langlands.Endoscopy.CoTempered.WeylInversions
import Langlands.Endoscopy.GenericIntertwining.PadicClassical
import Langlands.Endoscopy.GenericIntertwining.SameLeviFamily

/-! # Tits lifts and the Arthur factors of a stabilized Levi parameter -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered

open GenericIntertwining ClassicalTits LiftScalar ClassicalWeight ClassicalFold ClassicalPinned
open LocalFactor LocalFactor.CommonClosure LocalFactor.CommonClosureSpectral
open LocalFactor.CommonClosureWeilDeligne LocalFactor.NonabelianSystem VirtualRepresentation
open PadicLift Aubert.General WeylInversions
open scoped Classical Pointwise

universe u v l g r o

variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {V : Type r} [AddCommGroup V] [Module ℂ V]
  {D : Parabolic G} {Ω : Type o} [Monoid Ω]

/-- The signed realization, local constants and weight spaces for one Levi.
The factors of a single element use its own inversion sets. -/
structure ArthurLifts (π : Representation ℂ D.M V) (t : Ω → Lift D D)
    (κ εhalf : Ω → ℂ) where
  p : ℕ
  [prime : Fact p.Prime]
  F : PadicField.{u} p
  e : ReciprocityFamily F
  σ : Assignment.{u,v} F
  system : IsSystem F e σ
  E : Extension F
  ψ : AdditiveCharacter F E
  μ : SelfDualMeasure F E ψ
  w : weilSubgroup F E
  rec_neg : reciprocityUnits F e E w = -1
  Φ : GeometricFrobenius F E
  k : Kind
  n : ℕ
  L : Levi k n
  form : Form L
  K : Type l
  [field : Field K]
  [charZero : CharZero K]
  [algebra : Algebra E.field K]
  U : Frame k n K G
  frame : U.Realizes L D E.field
  s : Ω → Signed n
  one : s 1 = Signed.identity n
  mul : ∀ b a, s (b * a) = (s b).comp (s a)
  allowed : ∀ a, U.Allows (s a)
  relative : ∀ a, L.FullRelative L (s a)
  matrix_eq : ∀ a, U.read (t a).rep = matrix k K (s a)
  splitting : PadicClassical.Splitting F E ψ
  pair : Weight n → Pair.{u,v} F E
  cont : ∀ β, (pair β).toFiniteRepresentation.IsContinuous
  stable : ∀ a, ∀ β ∈ positiveWeights L ∪ -positiveWeights L,
    Nonempty (WeilDeligneRepresentation.Equiv (pair (move (s a) β)) (pair β))
  torus : Lattice n →+ Additive ℂˣ
  central : ∀ y : L.splitCenter, ∀ v : V, π (Frame.eval frame y (-1)) v =
    ((torus y.val).toMul : ℂ) • v
  path : ∀ a b, ∃ (P : Path (Weight n)) (x : L.splitCenter) (c : Weight n → L.splitCenter)
      (A R : Path (Lattice n)) (J : PadicClassical.Parameter.{u,v} ψ w L P),
    ClassicalWeight.Realizes L L L (s a) (s b) P x c ∧
    ClassicalFold.Realizes L L L (s a) (s b) A R ∧
    J.splitting = splitting ∧ J.pair = pair ∧ J.torus = torus
  values : ∀ a,
    let ε := fun β => conditionalEpsilonValue F e σ system E ψ μ.val (pair β) (cont β) Φ (1/2)
    let lam := fun z => ((splitting.root μ (shape L z)).toRank e σ system μ).factor
    κ a = (multiplier L ε lam (s a) : ℂ) ∧ εhalf a = (epsilon L ε (s a) : ℂ)

/-- The discrepancy is a central involution in the source Levi. The scalars
absorb it on sections in the final pullback parabolic. -/
def ArthurLiftLaw (π : Representation ℂ D.M V) (t : Ω → Lift D D) (κ : Ω → ℂ) : Prop :=
  (t 1).rep = 1 ∧ κ 1 = 1 ∧ ∀ a b : Ω,
    ∃ q : LiftProduct (t a) (t b) (t (b * a)), q.z ^ 2 = 1 ∧
      q.LeftCocycle q.transports_pullback (t b).transports_pullback
        (t (b * a)).transports_pullback π (κ a) (κ b) (κ (b * a))

/-- Lift and factor law with the Levi Weil–Deligne pairs of the Arthur parameter. -/
def ArthurLiftsStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {V : Type r} [AddCommGroup V] [Module ℂ V]
    {D : Parabolic G} {Ω : Type o} [Monoid Ω] {π : Representation ℂ D.M V}
    {t : Ω → Lift D D} {κ εhalf : Ω → ℂ},
    ArthurLifts.{u,v,l} π t κ εhalf → ArthurLiftLaw π t κ

end Langlands.Endoscopy.CoTempered

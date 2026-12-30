import Langlands.Stabilization.Local.SinglePlace
import Langlands.Stabilization.Local.MixedDescent
import Langlands.Stabilization.Local.EpsilonBound
import Langlands.Stabilization.Descent.ClassSupport
import Langlands.Endoscopy.MW.LeviWeyl

/-! # The geometric side on the Levi at the mixed epsilon tensor -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3700000
set_option maxRecDepth 4000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical TensorProduct

namespace Langlands.Stabilization.Local.CuspidalInsertion

open MixedDescent
open Descent Descent.StableCorrespondence Descent.GeometricCoefficients
open Endoscopy.Weighted.OrbitalGerm Endoscopy.MW

open Langlands.Global GroupScheme Endoscopy.SimultaneousTransfer Langlands.Stabilization.Spectral
open AdelicTwist.Stability
open Weighted PadicKey FiniteEpsilon FiniteEpsilon.Family Langlands.Stabilization.Local.Archimedean WeightedReal
open scoped Endoscopy.SimultaneousTransfer.PointInstances AdelicInduction
attribute [local instance] FiniteCompletion.valuativeRel FiniteCompletion.isNonarchimedeanLocalField
  twistedPointTotallyDisconnected

variable {F : Type} [Field F] [NumberField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom]
  {D : AdelicTwist F G} {E : AdelicTwist F M}
  {R : ProperLeviMap D E} {V : Finset (FinitePlace F)} {S : Family R V}

variable {A : Infinity E}

abbrev Form (S : Family R V) (A : Infinity E) := Module.Dual ℂ (S.Target ⊗[ℂ] A.Target)

/-- Factorization of a weighted row at a proper Levi below the selected one. -/
structure Factors (S : Family R V) (A : Infinity E) where
  P : SinglePlace.System (↥V ⊕ InfinitePlace F)
  fin : ∀ i, P.L (.inl i) → Module.Dual ℂ (sourceChart (S.A i).levi.X).almost.Q
  arch : ∀ v, P.L (.inr v) → Module.Dual ℂ (A.X v).Iac

namespace Factors
variable (B : Factors S A)

def rows (x : ∀ i, (sourceChart (S.A i).levi.X).almost.Q) (y : ∀ v, (A.X v).Iac) : B.P.Rows
  | .inl i => fun l => B.fin i l (x i)
  | .inr v => fun l => B.arch v l (y v)

def Splits (b : Form S A) : Prop :=
  ∀ x y, b (PiTensorProduct.tprod ℂ x ⊗ₜ[ℂ] PiTensorProduct.tprod ℂ y) =
    B.P.expansion (B.rows x y)

/-- Proper rows on a compact constant term factor through proper descent in
the original ambient group. The bottom row is an ordinary orbital integral. -/
def DescentAt (i : ↥V) : Prop :=
  (∀ l, l ≠ ⊤ → ∃ (N : SourceSpace (FiniteCompletion F i.val))
    (L : SourceLevi (S.A i).ambient.X N) (d : Module.Dual ℂ N.tests.Q),
    (¬ ∃ g, ∀ m, (rationalTwist (S.A i).ambient.X.α).conj g ((S.A i).L.L.chart.j m) ∈
      Set.range L.L.chart.j) ∧
    ∀ x, B.fin i l (S.compact i x) = d (L.constant S.laws x.val)) ∧
  ∃ (N : SourceSpace (FiniteCompletion F i.val)) (L : SourceLevi (S.A i).levi.X N),
    L.L.IsProper ∧ ∃ p : L.L.regular,
      B.fin i ⊥ = (sourceChart (S.A i).levi.X).almost.eval (L.L.ambient p)

end Factors

/-- Containment of the twisted spaces, tested on every scheme. -/
def Below (B L : LeviSpace E.theta.asIso) : Prop :=
  ∀ T, B.leviPoints E.theta.asIso T ⊆ L.leviPoints E.theta.asIso T

/-- Normalizers of the base space in the underlying Levi, modulo the
underlying group of the base space. -/
def relative (B L : LeviSpace E.theta.asIso) : Set (Set (rationalPoints M)) :=
  {s | ∃ g ∈ L.points, B.Transports B g ∧ s = B.coset g}

/-- The proper semi-standard Levi spaces with respect to a minimal twisted space. -/
structure Side (S : Family R V) (A : Infinity E) where
  base : LeviSpace E.theta.asIso
  minimal : ∀ B, Below (E := E) B base → Below (E := E) base B
  J : Type
  [finite : Fintype J]
  levi : J → LeviSpace E.theta.asIso
  contains : ∀ j, Below (E := E) base (levi j)
  proper : ∀ j, SubgroupFunctor.range (levi j).m ≠ ⊤
  distinct : ∀ j k, Below (E := E) (levi j) (levi k) → Below (E := E) (levi k) (levi j) → j = k
  exhaustive : ∀ L, Below (E := E) base L → SubgroupFunctor.range L.m ≠ ⊤ →
    ∃ j, Below (E := E) L (levi j) ∧ Below (E := E) (levi j) L
  input : J → Input F (places V)
  identify : ∀ j, (input j).G ≅ (levi j).M
  equivariant : ∀ j, (input j).X.twist.hom ≫ (identify j).hom =
    (identify j).hom ≫ (levi j).origin.actM.hom
  weighted : ∀ j, Dist (input j).ordinary →ₗ[ℂ] Form S A

attribute [instance] Side.finite

namespace Side
variable (U : Side S A)

def ratio (j : U.J) : ℂ :=
  (Nat.card ↥(relative (E := E) U.base (U.levi j)) : ℂ) / Nat.card ↥(U.base.weyl U.base)

def term (j : U.J) (O : (U.input j).Class) := U.weighted j ((U.input j).invariant O)

def geometric (B : Input F (places V)) (t : B.ordinary.Q) (h : S.Target ⊗[ℂ] A.Target) : ℂ :=
  (∑ᶠ O, B.invariant O t) + ∑ j, U.ratio j * ∑ᶠ O, U.term j O h

def Splits (i k : ↥V) : Prop :=
  ∀ j O, U.term j O ∈ Submodule.span ℂ {b | ∃ B : Factors S A,
    B.Splits b ∧ B.DescentAt i ∧ B.DescentAt k}

end Side

/-- Two finite places of relative cuspidality and cuspidal epsilon values. -/
def At (S : Family R V) (f : S.Test) (i : ↥V) : Prop :=
  CuspidalAt S f i ∧ EpsilonBound.Cuspidal (M := (S.A i).levi.X) (Twisted.epsilon (S.C i) (S.B i) (f i))

/-- The proper Levi terms of the inserted tensor vanish class by class. -/
def Statement : Prop :=
  SinglePlace.Statement → ∀ {F : Type} [Field F] [NumberField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom]
    {D : AdelicTwist F G} {E : AdelicTwist F M}
    {R : ProperLeviMap D E} {V : Finset (FinitePlace F)} (S : Family R V) (A : Infinity E)
    (f : S.Test) (g : A.Test) (U : Side S A) (i k : ↥V), i ≠ k → At S f i → At S f k →
    U.Splits i k → (∀ j O, U.term j O (A.h (S := S) f g) = 0) ∧
    ∀ (B : Input F (places V)) (t : B.ordinary.Q),
      U.geometric B t (A.h (S := S) f g) = ∑ᶠ O, B.invariant O t

#check Side.geometric
#check Statement

end Langlands.Stabilization.Local.CuspidalInsertion

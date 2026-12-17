import Langlands.Ngo.DeltaCodimension.RootStratum
import Langlands.AlgebraicGeometry.ArcImage

/-! # Jet images and the codimension formula for root valuation strata -/

set_option autoImplicit false
noncomputable section

open Topology
open Langlands.AlgebraicGeometry (schemeCodim)
open scoped ENat

namespace Langlands.Ngo.DeltaCodimension

open Module RootValuation AffineJet

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

/-- The expected order of the Jacobian in the unramified parameter. -/
def stratumIndex (k : Type*) [Field k] [Fintype ι] (P : RootDatum ι X Y)
    [Finite P.weylGroup] (w : P.weylGroup) (m : ι → ℕ) : ℕ :=
  ((∑ i, m i) + orderOf w * conductor (Local.lieAction k P w)) / (2 * orderOf w)

/-- The image on scheme points, allowing any integral and twisted bases. -/
def jetStratum {k : Type*} [Field k] [Module.Free ℤ X] [Module.Finite ℤ X]
    {P : RootDatum ι X Y} [Finite P.weylGroup] (F : ToralGenerators k P)
    (w : P.weylGroup) (ζ : k) (m : ι → ℕ) (N : ℕ) :
    Set (space k (Fin (finrank ℤ X)) N) :=
  {z | ∃ (B : Basis (Fin (finrank ℤ X)) ℤ X)
      (E : TwistedBasis (Local.lieAction k P w) ζ (orderOf w) (finrank ℤ X))
      (g : Fin (finrank ℤ X) → MvPolynomial (Fin (finrank ℤ X)) (PowerSeries k)),
    E.IsTwist (cartanBasis k B) (F.polynomial B) g ∧
      z ∈ jetMorphism N g '' E.sourceLocus N (rootForm k P) m}

/-- On a nonempty stratum the index is exact, and the orders of opposite roots
give a level bound for the twisted source. -/
def StratumIndexStatement : Prop :=
  ∀ (k ι X Y : Type*) [Field k] [IsAlgClosed k] [Fintype ι] [AddCommGroup X] [AddCommGroup Y]
    [Module.Free ℤ X] [Module.Finite ℤ X] [Module.Free ℤ Y] [Module.Finite ℤ Y]
    (P : RootDatum ι X Y) [P.IsReduced] [Finite P.weylGroup] (b : P.Base),
    GoodCharacteristic k b → ∀ (F : ToralGenerators k P) (w : P.weylGroup) (ζ : k) (m : ι → ℕ),
    IsPrimitiveRoot ζ (orderOf w) → (rootStratum F w ζ m).Nonempty →
    let e := stratumIndex k P w m
    let W := Local.lieAction k P w
    2 * orderOf w * e = (∑ i, m i) + orderOf w * conductor W ∧
    (∀ i, m i ≤ orderOf w * e) ∧
    ∀ (B : Basis (Fin (finrank ℤ X)) ℤ X)
      (E : TwistedBasis W ζ (orderOf w) (finrank ℤ X))
      (g : Fin (finrank ℤ X) → MvPolynomial (Fin (finrank ℤ X)) (PowerSeries k)),
      E.IsTwist (cartanBasis k B) (F.polynomial B) g →
      ∀ x ∈ E.sourceArcs (rootForm k P) m, jacobianOrder g x = ↑e

/-- The finite-level image for `2 * e < N` is independent of the chosen bases.
Its codimension adds the Jacobian order to the linear cost. -/
def StratumJetsStatement : Prop :=
  ∀ (k ι X Y : Type*) [Field k] [IsAlgClosed k] [Fintype ι] [AddCommGroup X] [AddCommGroup Y]
    [Module.Free ℤ X] [Module.Finite ℤ X] [Module.Free ℤ Y] [Module.Finite ℤ Y]
    (P : RootDatum ι X Y) [P.IsReduced] [Finite P.weylGroup] (b : P.Base),
    GoodCharacteristic k b → ∀ (F : ToralGenerators k P) (w : P.weylGroup) (ζ : k) (m : ι → ℕ),
    IsPrimitiveRoot ζ (orderOf w) → (rootStratum F w ζ m).Nonempty →
    let e := stratumIndex k P w m
    let W := Local.lieAction k P w
    ∀ N : ℕ, 2 * e < N →
    let Z := jetStratum F w ζ m N
    Admissible N (rootStratum F w ζ m) ∧ IsConstructible Z ∧ IsIrreducible Z ∧
    (∀ a, a ∈ rootStratum F w ζ m ↔ point (RingHom.id k) (truncate N a) ∈ Z) ∧
    schemeCodim Z = ↑(linearCost (rootForm k P) W ζ m (orderOf w * N) + e) ∧
    ∀ (B : Basis (Fin (finrank ℤ X)) ℤ X)
      (E : TwistedBasis W ζ (orderOf w) (finrank ℤ X))
      (g : Fin (finrank ℤ X) → MvPolynomial (Fin (finrank ℤ X)) (PowerSeries k)),
      E.IsTwist (cartanBasis k B) (F.polynomial B) g →
      Z = jetMorphism N g '' E.sourceLocus N (rootForm k P) m

end Langlands.Ngo.DeltaCodimension

import Langlands.Covering.BrylinskiDeligne.WeissmanTwistData
import Langlands.RingTheory.Coalgebra.DiagonalizableCentralCoaction
import Langlands.GaloisCohomology.Local.Arithmetic.Powers

/-! # Weissman's L-group over `Fˣ/Fˣⁿ`: the double-twisted coordinate Hopf algebra

The coordinate Hopf algebra `O(G^∨)` of the dual group of the degree-`n` cover is graded by the
characters `Y_{Q,n}/Y^sc_{Q,n}` of its centre, through the central coordinate map of the
embedding of the centre. The central double twist of `O(G^∨)` over the finite group
`E = Fˣ/Fˣⁿ` with Weissman's twisting datum is a commutative `k`-algebra; given the coalgebra,
bialgebra and antipode axioms of the central double twist it is a commutative Hopf algebra, and
its relative spectrum is a group scheme over `k`, Weissman's L-group over `E`. -/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry Langlands.GroupScheme Langlands.GaloisCohomology
open Langlands.RingTheory.GroupAlgebraComodule
open scoped CategoryTheory.MonObj

namespace Langlands.Covering.BrylinskiDeligne

attribute [local instance] SplitPinning.isReduced finiteCocharacterLattice

section Centre

variable {F : Type u} [Field F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {P : SplitPinning G} (Q : WeylInvariantQuadraticForm P) (n : ℕ) [NeZero n]
    (k : Type u) [Field k]

private local instance : IsAffine (dualGroup Q n k).X.left :=
  isAffine_of_isAffineHom (dualGroup Q n k).X.hom

/-- The coordinate map `O(G^∨) → k[Y_{Q,n}/Y^sc_{Q,n}]` of the embedding of the centre
`D(Y_{Q,n}/Y^sc_{Q,n})` into the dual group. -/
def dualCentreCoordinateMap :
    AffineCoordinates.hopfAlgebra (dualGroup Q n k) ⟶
      Diagonalizable.hopfAlgebra (CommRingCat.of k) (weissmanCentreLattice Q n) :=
  AffineCoordinates.diagonalizablePullback (dualCentreHom Q n k)

/-- The coordinate map of the centre is a central coaction. -/
theorem isCentral_dualCentreCoordinateMap :
    IsCentral (dualCentreCoordinateMap Q n k).hom :=
  AffineCoordinates.isCentral_diagonalizablePullback (isCentral_dualCentreHom Q n k)

end Centre

section Units

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

private local instance : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
private local instance : ValuativeRel F.Carrier := F.canonicalTopologicalData.valuativeRel
private local instance : IsNonarchimedeanLocalField F.Carrier := F.canonicalTopologicalData.localField

variable (n : ℕ) [NeZero n]

/-- `Fˣ/Fˣⁿ` is finite. -/
theorem finite_unitsModPow : Finite (UnitsModPow F.Carrier n) := by
  have : CharZero F.Carrier :=
    charZero_of_injective_algebraMap (algebraMap (Padic p) F.Carrier).injective
  exact Local.finite_quotient_range_powMonoidHom (Nat.cast_ne_zero.2 (NeZero.ne n))

/-- The chosen `Fintype` structure on `Fˣ/Fˣⁿ`. -/
@[instance_reducible]
def unitsModPowFintype : Fintype (UnitsModPow F.Carrier n) :=
  @Fintype.ofFinite _ (finite_unitsModPow F n)

/-- The chosen decidable equality on `Fˣ/Fˣⁿ`. -/
@[instance_reducible]
def unitsModPowDecidableEq : DecidableEq (UnitsModPow F.Carrier n) :=
  Classical.decEq _

end Units

section LGroup

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

private local instance : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
private local instance : ValuativeRel F.Carrier := F.canonicalTopologicalData.valuativeRel
private local instance : IsNonarchimedeanLocalField F.Carrier := F.canonicalTopologicalData.localField

variable {G : GroupScheme (Spec (CommRingCat.of F.Carrier))} [IsAffineHom G.X.hom]
  {P : SplitPinning G} (Q : WeylInvariantQuadraticForm P) (n : ℕ) [NeZero n]
  (hζ : (primitiveRoots n F.Carrier).Nonempty) (k : Type u) [Field k]
  (χ : rootsOfUnity n F.Carrier →* kˣ) (D : Bisector Q.form) (hfair : D.IsFair P)

private local instance : IsAffine (dualGroup Q n k).X.left :=
  isAffine_of_isAffineHom (dualGroup Q n k).X.hom

attribute [local instance] unitsModPowFintype unitsModPowDecidableEq

/-- The coordinate algebra of Weissman's L-group over `E = Fˣ/Fˣⁿ`: the central double twist of
`O(G^∨)` by Weissman's twisting datum, a commutative `k`-algebra on the functions
`Fˣ/Fˣⁿ → O(G^∨)`. -/
abbrev WeissmanLGroupCoordinates : Type u :=
  DoubleTwist (dualCentreCoordinateMap Q n k).hom (weissmanTwistDatum F Q n hζ χ D hfair)

/-- The commutative Hopf algebra structure on the coordinate algebra of Weissman's L-group,
given the coalgebra, bialgebra and antipode axioms of the central double twist. -/
abbrev weissmanLGroupHopfAlgebra (h₁ : DoubleTwistCoalgebraStatement.{u, u, u, u})
    (h₂ : DoubleTwistBialgebraStatement.{u, u, u, u})
    (h₃ : DoubleTwistAntipodeStatement.{u, u, u, u}) :
    HopfAlgebra k (WeissmanLGroupCoordinates F Q n hζ k χ D hfair) :=
  DoubleTwist.hopfAlgebra
    (h₁ k _ _ (UnitsModPow F.Carrier n) _ (isCentral_dualCentreCoordinateMap Q n k) _)
    (h₂ k _ _ (UnitsModPow F.Carrier n) _ (isCentral_dualCentreCoordinateMap Q n k) _)
    (h₃ k _ _ (UnitsModPow F.Carrier n) _ (isCentral_dualCentreCoordinateMap Q n k) _)

/-- The coordinate Hopf algebra of Weissman's L-group, as an object of `CommHopfAlgCat`. -/
def weissmanLGroupHopf (h₁ : DoubleTwistCoalgebraStatement.{u, u, u, u})
    (h₂ : DoubleTwistBialgebraStatement.{u, u, u, u})
    (h₃ : DoubleTwistAntipodeStatement.{u, u, u, u}) : CommHopfAlgCat.{u} (CommRingCat.of k) :=
  letI := weissmanLGroupHopfAlgebra F Q n hζ k χ D hfair h₁ h₂ h₃
  CommHopfAlgCat.of (CommRingCat.of k) (WeissmanLGroupCoordinates F Q n hζ k χ D hfair)

/-- Weissman's L-group over `E = Fˣ/Fˣⁿ`: the relative spectrum of the double-twisted
coordinate Hopf algebra, a group scheme over `k`. -/
def weissmanLGroup (h₁ : DoubleTwistCoalgebraStatement.{u, u, u, u})
    (h₂ : DoubleTwistBialgebraStatement.{u, u, u, u})
    (h₃ : DoubleTwistAntipodeStatement.{u, u, u, u}) : GroupScheme (Spec (CommRingCat.of k)) :=
  (hopfSpec (CommRingCat.of k)).obj (op (weissmanLGroupHopf F Q n hζ k χ D hfair h₁ h₂ h₃))

end LGroup

end Langlands.Covering.BrylinskiDeligne

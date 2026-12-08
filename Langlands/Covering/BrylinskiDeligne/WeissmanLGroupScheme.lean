import Langlands.Covering.BrylinskiDeligne.WeissmanLGroup
import Langlands.RingTheory.Coalgebra.GroupAlgebraDoubleTwistCoalgebra
import Langlands.RingTheory.Coalgebra.GroupAlgebraDoubleTwistBialgebra
import Langlands.RingTheory.Coalgebra.GroupAlgebraDoubleTwistAntipode
import Langlands.RingTheory.Coalgebra.DoubleTwistStructureMaps

/-! # Weissman's L-group over `Fˣ/Fˣⁿ` as a group scheme

The coalgebra, bialgebra and antipode axioms of the central double twist are proved
(`doubleTwistCoalgebraStatement`, `doubleTwistBialgebra`, `doubleTwistAntipodeStatement`), so
the coordinate algebra of Weissman's L-group carries a Hopf algebra structure with no further
hypothesis and its relative spectrum is a group scheme over `k`. Evaluation at the identity
fibre is a surjective bialgebra homomorphism onto `O(G^∨)`, a morphism of `CommHopfAlgCat`; its
spectrum is the homomorphism of group schemes `G^∨ → ᴸG_E` (Weissman, Theorem 3.16). -/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry Langlands.GroupScheme Langlands.GaloisCohomology
open Langlands.RingTheory.GroupAlgebraComodule
open scoped CategoryTheory.MonObj

namespace Langlands.Covering.BrylinskiDeligne

attribute [local instance] SplitPinning.isReduced finiteCocharacterLattice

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

/-- The Hopf algebra structure on the coordinate algebra of Weissman's L-group, obtained from
the proved axioms of the central double twist. -/
instance weissmanLGroupCoordinatesHopfAlgebra :
    HopfAlgebra k (WeissmanLGroupCoordinates F Q n hζ k χ D hfair) :=
  weissmanLGroupHopfAlgebra F Q n hζ k χ D hfair doubleTwistCoalgebraStatement
    doubleTwistBialgebra doubleTwistAntipodeStatement

/-- The coordinate Hopf algebra of Weissman's L-group, as an object of `CommHopfAlgCat`. -/
abbrev weissmanLGroupCoordinateHopf : CommHopfAlgCat.{u} (CommRingCat.of k) :=
  CommHopfAlgCat.of (CommRingCat.of k) (WeissmanLGroupCoordinates F Q n hζ k χ D hfair)

/-- Weissman's L-group over `E = Fˣ/Fˣⁿ`, a group scheme over `k`: the relative spectrum of
the double-twisted coordinate Hopf algebra. -/
def weissmanLGroupScheme : GroupScheme (Spec (CommRingCat.of k)) :=
  (hopfSpec (CommRingCat.of k)).obj (op (weissmanLGroupCoordinateHopf F Q n hζ k χ D hfair))

/-- The coordinate Hopf algebra agrees with the one built from arbitrary proofs of the three
double-twist axiom statements. -/
theorem weissmanLGroupHopf_eq_coordinateHopf (h₁ : DoubleTwistCoalgebraStatement.{u, u, u, u})
    (h₂ : DoubleTwistBialgebraStatement.{u, u, u, u})
    (h₃ : DoubleTwistAntipodeStatement.{u, u, u, u}) :
    weissmanLGroupHopf F Q n hζ k χ D hfair h₁ h₂ h₃ =
      weissmanLGroupCoordinateHopf F Q n hζ k χ D hfair :=
  rfl

/-- The group scheme agrees with the one built from arbitrary proofs of the three double-twist
axiom statements. -/
theorem weissmanLGroup_eq_weissmanLGroupScheme (h₁ : DoubleTwistCoalgebraStatement.{u, u, u, u})
    (h₂ : DoubleTwistBialgebraStatement.{u, u, u, u})
    (h₃ : DoubleTwistAntipodeStatement.{u, u, u, u}) :
    weissmanLGroup F Q n hζ k χ D hfair h₁ h₂ h₃ =
      weissmanLGroupScheme F Q n hζ k χ D hfair :=
  rfl

/-- Evaluation at the identity fibre `F ↦ F(1)`, a homomorphism of bialgebras from the
coordinate algebra of Weissman's L-group to `O(G^∨)`. -/
def weissmanLGroupFibreOne :
    WeissmanLGroupCoordinates F Q n hζ k χ D hfair →ₐc[k]
      AffineCoordinates.hopfAlgebra (dualGroup Q n k) where
  __ := doubleTwistFibreOne (dualCentreCoordinateMap Q n k).hom
    (weissmanTwistDatum F Q n hζ χ D hfair)
  map_smul' := map_smul (doubleTwistFibreOne (dualCentreCoordinateMap Q n k).hom
    (weissmanTwistDatum F Q n hζ χ D hfair))
  counit_comp := (doubleTwistCounit_eq_counit_comp_fibreOne _ _).symm
  map_comp_comul := LinearMap.ext fun f => map_fibreOne_doubleTwistComul _ _ f

/-- The value of evaluation at the identity fibre. -/
theorem weissmanLGroupFibreOne_apply (f : WeissmanLGroupCoordinates F Q n hζ k χ D hfair) :
    weissmanLGroupFibreOne F Q n hζ k χ D hfair f =
      evalFibre (dualCentreCoordinateMap Q n k).hom (weissmanTwistDatum F Q n hζ χ D hfair) 1 f :=
  rfl

/-- Evaluation at the identity fibre is surjective. -/
theorem weissmanLGroupFibreOne_surjective :
    Function.Surjective (weissmanLGroupFibreOne F Q n hζ k χ D hfair) :=
  doubleTwistFibreOne_surjective _ _

/-- The homomorphism of group schemes `G^∨ → ᴸG_E` over `k`: the spectrum of evaluation at the
identity fibre, composed with the identification of `G^∨` with the spectrum of its coordinate
Hopf algebra. -/
def dualGroupToWeissmanLGroup :
    dualGroup Q n k ⟶ weissmanLGroupScheme F Q n hζ k χ D hfair :=
  (AffineCoordinates.hopfSpecIso (dualGroup Q n k)).inv ≫
    (hopfSpec (CommRingCat.of k)).map
      (CommHopfAlgCat.ofHom (weissmanLGroupFibreOne F Q n hζ k χ D hfair)).op

end Langlands.Covering.BrylinskiDeligne

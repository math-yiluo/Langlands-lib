import Langlands.Endoscopy.MW.MatrixDatum
import Langlands.Stabilization.Elliptic.DualModel.LGroup
import Langlands.Stabilization.Descent.GeometricCoefficients

/-! # A common finite action for the Galois group and the pinned dual twist -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option maxRecDepth 3200
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent.ParticularDual

open GroupScheme GeometricCoefficients Endoscopy Endoscopy.LocalDuality
open Endoscopy.Generic Endoscopy.Parameter Elliptic.DualModelConstruction

attribute [local instance] Endoscopy.MW.geometricAffine

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom]

/-- The two matrices to choose when making a global triplet. -/
structure Coordinates (F : Type) [Field F] where
  L : MatrixLGroup (Field.absoluteGaloisGroup F)
  t : ComplexGL L.n

/-- A finite group indexing the blocks of the induced representation.
The element for the twist acts by the inverse based automorphism. -/
structure Blocks (d : GaloisPinningData F (AlgebraicClosure F) G) (θ : G ≅ G) where
  Q : Type
  [group : Group Q]
  [finite : Fintype Q]
  [dec : DecidableEq Q]
  φ : Q →* basedAutomorphisms (pinningDatum d).datum (pinningDatum d).base
  q : Field.absoluteGaloisGroup F →* Q
  p : Q
  star : ∀ τ, φ (q τ) = pinningStar d τ
  kernel : (pinningStar d).ker ≤ q.ker
  twist : φ p = (Endoscopy.MW.pinnedTwist d θ)⁻¹
  commute : ∀ τ, Commute p (q τ)

attribute [instance] Blocks.group Blocks.finite Blocks.dec

/-- The matrix coordinates are defined before any choice of a global family. -/
def Blocks.coordinates {d : GaloisPinningData F (AlgebraicClosure F) G} {θ : G ≅ G}
    (B : Blocks d θ) : Coordinates F :=
  ⟨lgroup (pinningDatum d) B.φ B.q, blockShift (pinningDatum d) B.p⟩

/-- Read both entries from the same global triplet. -/
def selected (X : Triplet F) : Coordinates F := ⟨X.base.galoisL, X.dualTwist⟩

local instance affine (C : Geometric.Component F) : IsAffineHom C.G.X.hom :=
  C.reductive.isAffineHom

local instance finiteType (C : Geometric.Component F) : LocallyOfFiniteType C.G.X.hom := by
  let := C.reductive.smooth
  infer_instance

abbrev Pin (X : Triplet F) := GaloisPinningData F (AlgebraicClosure F) X.group.G

/-- Only the two raw coordinate choices are prescribed. -/
def Uses (X : Triplet F) (d : Pin X) : Prop :=
  ∃ B : Blocks d X.twist, selected X = B.coordinates

/-- Extract the chart on the given Weil pullback, with section trivial
on the kernel of the based action. -/
structure Chart (X : Triplet F) (d : Pin X) where
  C : Endoscopy.MW.MatrixChart d X.base.projection X.twist
  same : C.L = X.L
  normalized : ∀ w, pinningStar d (X.base.projection w) = 1 → C.σ w = 1

/-- Finite actions exist for every finite geometric outer order. At an
occurrence using their coordinates the representation and section can be
chosen to be the very same blocks and shifts. -/
def BlocksStatement : Prop :=
  (∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (d : GaloisPinningData F (AlgebraicClosure F) G)
    (θ : G ≅ G), SimultaneousTransfer.FiniteGeometricOuterOrder θ → Nonempty (Blocks d θ)) ∧
  ∀ {F : Type} [Field F] [NumberField F] (X : Triplet F) (d : Pin X)
    (B : Blocks d X.twist), selected X = B.coordinates →
    ∃ A : Chart X d, HEq A.C.R (bigRep (pinningDatum d) B.φ) ∧
      ∀ w, HEq (A.C.σ w) (blockShift (pinningDatum d) (B.q (X.base.projection w)))

end Langlands.Stabilization.Descent.ParticularDual

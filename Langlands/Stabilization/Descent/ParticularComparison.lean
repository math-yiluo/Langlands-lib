import Langlands.Stabilization.Descent.ParticularDual
import Langlands.Stabilization.Descent.ParticularOrigin
import Langlands.Stabilization.Descent.ParticularModels

/-! # The pinned fixed dual in the chosen matrix triplet -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
set_option maxRecDepth 3200
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent.ParticularDual

open GroupScheme Endoscopy Endoscopy.MW Endoscopy.LocalDuality Endoscopy.Parameter
open Endoscopy.SimultaneousTransfer Elliptic Ngo

attribute [local instance] affine finiteType Endoscopy.MW.geometricAffine

variable {F : Type} [Field F] [NumberField F]

/-- The matrix chart, represented dual torus, Weil splitting and maximal
datum on the same triplet. All matrices after transport have the size of
`X.base.L`. The left coefficient of the twisted element is one. -/
structure Comparison (X : GeometricCoefficients.Triplet F) (d : Pin X) where
  A : Chart X d
  R : MatrixRepresentation (DualGroup d) (Fin X.base.L.n)
  rep_eq : HEq A.C.R R
  closed : IsClosedSubgroup R
  faithful : Function.Injective R.rationalMatrix
  range_eq : R.rationalMatrix.range = X.base.L.dual
  maximal : IsMaximalTorus d.inclusion
  model : DualModel F X.group.G X.base.galoisL
  embed_eq : model.embed (choice X.group d maximal) =
    R.rationalMatrix.comp (dualSection (pinningDatum d))
  roots : ∀ ν, IsDualRoot (choice X.group d maximal) X.base.galoisL
    (model.embed (choice X.group d maximal)) ν ↔ ν ∈ Set.range d.rootDatum.coroot
  σ : X.base.W →* ComplexGL X.base.L.n
  section_eq : HEq A.C.σ σ
  continuous : Continuous σ
  weil : ∀ w x, σ w * R.rationalMatrix x * (σ w)⁻¹ =
    R.rationalMatrix (dualWeilAction d X.base.projection.toMonoidHom w x)
  twist : ∀ x, X.dualTwist * R.rationalMatrix x * X.dualTwist⁻¹ =
    R.rationalMatrix (dualPointTwist d X.twist x)
  commute : ∀ w, Commute X.dualTwist (σ w)
  finite : ∃ n : ℕ, 0 < n ∧ X.dualTwist ^ n = 1
  extension : MulAut (LGroup d X.base.projection.toMonoidHom)
  extends_twist : ExtendsTwist d X.base.projection.toMonoidHom X.twist extension
  M : Maximal X
  entry_eq : HEq (A.C.twistedEntry 1) M.D.datum.s
  prescribed : HEq (A.C.matrixCocycle 1) X.a
  actual : HEq (A.C.matrixCocycle 1) M.D.cocycle
  section_mem : ∀ w, (σ w, w) ∈ M.D.datum.group
  fixed_eq : fixed X = R.rationalMatrix '' {x | dualPointTwist d X.twist x = x}
  connected : IsConnected (fixed X)
  center_eq : Endoscopy.Data.center X.base.L = ⊥
  rigid : M.Rigid

/-- The forward construction on the actual matrix coordinates. The automorphism
is pinned after changing the origin, while all matrix statements use the
original twist of the triplet. -/
def ComparisonStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] (X : GeometricCoefficients.Triplet F)
    (d : Pin X) (a : rationalPoints X.group.G) (b : d.toSplitPinning.Iso d.toSplitPinning),
    IsSimplyConnected X.group.G → TransferFactor.IsRationalSplitting d →
    b.groupIso = (GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).mapIso
      (adjointAt X.twist a) → X.a = 1 → Uses X d →
    Aligned d X.twist a b ∧ Nonempty (Comparison X d)

end Langlands.Stabilization.Descent.ParticularDual

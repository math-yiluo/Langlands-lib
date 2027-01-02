import Langlands.Ngo.OrdinaryResultant
import Langlands.Ngo.Local.TwistedDisc

/-! # Integral Lie colength and the ordinary transfer exponent -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Ngo
open Cameral
universe u i y
attribute [local instance] OrdinaryPair.baseField OrdinaryPair.field OrdinaryPair.valuation
  OrdinaryPair.topology OrdinaryPair.localField OrdinaryPair.algebra HasTransfer.affinePull

/-- The full transfer on the original integral models has Lie colength equal
to the exponent computed from the two geometric discriminants. -/
def OrdinaryTransferLengthStatement : Prop :=
  ∀ (P : OrdinaryPair.{u,i,y})
    (M : GroupScheme P.A.base.bundle.left) (N : GroupScheme P.B.base.bundle.left)
    [IsAffineHom M.X.hom] [IsAffineHom N.X.hom] [Smooth M.X.hom] [Smooth N.X.hom]
    (e : Evaluation P.A M) (e' : Evaluation P.B N) (m : (baseChange P.ν.left).obj M ⟶ N),
    e.IsRoot → e'.IsRoot → MatchesTransfer P.framed e e' m →
    Loop.lieColength (Loop.parameterMap P.ν.left m P.section₀.left) = ↑P.exponent

end Langlands.Ngo

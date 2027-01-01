import Langlands.Stabilization.Descent.PGL2Quotient
import Langlands.Endoscopy.EllipticSL2.Scheme
import Langlands.Endoscopy.SimultaneousTransfer.Source
import Langlands.GroupScheme.Rational.SplitTorus
import Langlands.Stabilization.TwistedElliptic.StableIndex

/-! # The neutral centralizer of the involution on the adjoint quotient -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent

open GroupScheme TwistedElliptic

namespace PGL2Involution

abbrev normTorus := Endoscopy.EllipticSL2.schemeTorus (-1 : ℚ)

variable {G : OverQ} (q : GLscheme ⟶ G) (hG : IsConnectedReductive G)

abbrev central := Centralizer.full hG (Iso.refl G) (point q)

/-- The actual inclusion of the identity component in the ambient adjoint group. -/
def neutralι : identityComponent (central q hG).group ⟶ G :=
  identityComponentι _ ≫ (central q hG).hom

/-- Recognition of a subgroup by the inverse image of its field points in GL₂. -/
def Preimage {T : OverQ} (i : T ⟶ G) : Prop :=
  ∀ (k : Type) [Field k] [Algebra ℚ k],
    let R := CommAlgCat.of ℚ k
    ∀ x : GLscheme.affinePoints R,
      GLscheme.affinePointsTarget q R x ∈ (T.affinePointsTarget i R).range ↔
      GeneralLinear.affinePointsEquiv (Fin 2) (CommRingCat.of ℚ) R x ∈ upstairs k

end PGL2Involution

open PGL2Involution

/-- The neutral and stable subgroups agree with the same anisotropic maximal torus. -/
def PGL2CentralizerStatement : Prop :=
  PGL2InvolutionStatement → PGL2QuotientStatement →
  ∀ (G : OverQ) (q : GLscheme ⟶ G) (hG : IsConnectedReductive G), IsAdjointQuotient q →
    Endoscopy.SimultaneousTransfer.TwistedSemisimple (Iso.refl G) (point q) ∧
    IsQuasiSemisimple (Iso.refl G) (point q) ∧
    IsAnisotropic (identityComponent (central q hG).group) ∧
    (∃ e : normTorus.toGrp ≅ identityComponent (central q hG).group,
      IsMaximalTorus (T := normTorus) (e.hom ≫ neutralι q hG)) ∧
    Preimage q (neutralι q hG) ∧
    (∃ e : Centralizer.stable hG (Iso.refl G) (point q) ≅ identityComponent (central q hG).group,
      e.hom ≫ neutralι q hG = Centralizer.stableι hG (Iso.refl G) (point q))

end Langlands.Stabilization.Descent

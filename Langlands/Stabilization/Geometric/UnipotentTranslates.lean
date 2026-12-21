import Langlands.Stabilization.Geometric.UnipotentCoefficients
import Langlands.Stabilization.Geometric.CentralTranslates

/-!
# Central translates of the unipotent forms

J. Arthur, *A stable trace formula III. Proof of the main theorems* (2003), §2, p. 16.
For `z` in Arthur's group `Z(G)^-_{V,o}` (`GlobalCentre.BoundedQuotient`) this file defines the
translated forms `I_{z,unip}(f,S) = I_unip(f_z,S)` and their endoscopic and stable analogues.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Global
open scoped CategoryTheory.MonObj

universe u v w r v₁ w₁ r₁

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}

/-! ### The translated unipotent forms -/

namespace GlobalCentralTorus.UnramifiedProduct.Indexed

variable {Z : GlobalCentralTorus G} {ζ : Z.Character} [DecidableEq (Place F)]
    {V S : Finset (Place F)} {TV : GeometricTests ζ V} {DV : DistributionBasis ζ V TV}
    {TS : GeometricTests ζ S} {DS : DistributionBasis ζ S TS}
    {P : UnramifiedProduct DV DS} (I : P.Indexed) (C : CoefficientFamilies.{u,v,w,r} DS)
    (Q : GlobalCentre G) (hT : Q.TranslationInvariant Z V TV.space)

/-- `I_{z,unip}(f,S) = I_unip(f_z,S)` for `z ∈ Z(G)^-_{V,o}`. -/
def translateUnipotentForm (u : P.tests) (z : Q.BoundedQuotient Z V) (f : TV.space) : ℂ :=
  I.unipotentForm C u (Q.classTranslate TV hT z f)

/-- `I^E_{z,unip}(f,S) = I^E_unip(f_z,S)` for `z ∈ Z(G)^-_{V,o}`. -/
def translateEndoscopicUnipotentForm (CV : CoefficientFamilies.{u,v₁,w₁,r₁} DV) (u : P.tests)
    (z : Q.BoundedQuotient Z V) (f : TV.space) : ℂ :=
  I.endoscopicUnipotentForm C CV u (Q.classTranslate TV hT z f)

/-- `S^G_{z,unip}(f,S) = S^G_unip(f_z,S)` for `z ∈ Z(G)^-_{V,o}` and quasisplit `G`. -/
def translateStableUnipotentForm (CV : CoefficientFamilies.{u,v₁,w₁,r₁} DV)
    (h : G.toMultipleGroup.IsQuasiSplit) (u : P.tests) (z : Q.BoundedQuotient Z V)
    (f : TV.space) : ℂ :=
  I.stableUnipotentForm C CV h u (Q.classTranslate TV hT z f)

end GlobalCentralTorus.UnramifiedProduct.Indexed

end Langlands.Stabilization.Geometric

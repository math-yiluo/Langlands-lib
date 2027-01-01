import Langlands.Ngo.OrdinaryCount
import Langlands.GroupScheme.Loop.ParameterMap

/-! # Endoscopic transfer on the full and neutral integral models -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 50000
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Ngo
universe u i y
attribute [local instance] OrdinaryPair.baseField OrdinaryPair.field OrdinaryPair.valuation
  OrdinaryPair.topology OrdinaryPair.localField OrdinaryPair.algebra
attribute [local instance] Nonstandard.PinnedOrbit.affine
set_option backward.isDefEq.respectTransparency false

/-- Specialization of cameral transfer extends each matching generic
isomorphism, compatibly with the inclusions of the relative identity components. -/
def OrdinaryIntegralTransferStatement : Prop :=
  ∀ P : OrdinaryPair.{u,i,y},
  ∃ m : (baseChange P.ν.left).obj P.ambient.pair.centralizer ⟶ P.endoscopic.pair.centralizer,
  Cameral.MatchesTransfer P.framed P.ambient.evaluation P.endoscopic.evaluation m ∧
  ∀ (f : P.J.group.toGrp ≅ P.K.group.toGrp), Cameral.MatchesTori P.framed P.J P.K f.hom →
  ∀ (ha : IsAffineHom P.ambient.pair.centralizer.X.hom) (hs : Smooth P.ambient.pair.centralizer.X.hom)
    (ha' : IsAffineHom P.endoscopic.pair.centralizer.X.hom) (hs' : Smooth P.endoscopic.pair.centralizer.X.hom),
    let U := P.ambient.sectionModel (P.section₀ ≫ P.ν) P.generic_transfer ha hs
    let V := P.endoscopic.sectionModel P.section₀ P.generic ha' hs'
    ∃ Φ : U.Hom V f.hom,
      HEq Φ.hom (Loop.parameterMap (M := P.ambient.pair.centralizer)
        (N := P.endoscopic.pair.centralizer) P.ν.left m P.section₀.left) ∧
      ∀ (M : IntegralModel ↥𝒪[P.F] P.F P.J.group.toGrp) (N : IntegralModel ↥𝒪[P.F] P.F P.K.group.toGrp)
        (j : M.Hom U (𝟙 _)) (l : N.Hom V (𝟙 _)),
        IsRelativeIdentityComponent U.group j.hom → IsRelativeIdentityComponent V.group l.hom →
        ∃ ψ : M.Hom N f.hom, ψ.hom ≫ l.hom = j.hom ≫ Φ.hom

end Langlands.Ngo

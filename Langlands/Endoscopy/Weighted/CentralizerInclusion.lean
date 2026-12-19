import Langlands.Endoscopy.Weighted.CentralizerModel
import Langlands.Endoscopy.Weighted.TwistedHeight

/-! # The inclusion of the connected centralizer -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme Langlands.AlgebraicGeometry.PointTopology

universe u v w

attribute [local instance] twistedHeightTopology

/-- The inclusion `D → G` of the connected centralizer is a monomorphism of schemes over the
base. -/
theorem CentralizerPoint.mono_incl {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] {X : Type v} {B : TwistedSpace (rationalPoints G) X}
    {U : TwistedUnit B} {m : M ⟶ G} {T : TwistedLeviModel B U m} {H : Type w} [Group H]
    [TopologicalSpace H] {i : rationalPoints G →* H} {j : X → H} (P : CentralizerPoint T i j) :
    Mono P.incl.hom.hom := by
  have h₁ : Mono (identityComponentι P.fixed).hom.hom :=
    IdentityComponent.mono_hom_hom (identityComponentι P.fixed)
  have h₂ : Mono P.fix.hom.hom := P.represents.1
  rw [CentralizerPoint.incl, Grp.comp_hom_hom]
  exact mono_comp _ _

end Langlands.Endoscopy.Weighted

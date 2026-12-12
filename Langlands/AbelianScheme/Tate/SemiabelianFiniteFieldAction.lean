import Langlands.AbelianScheme.Tate.FiniteFieldPointAction
import Langlands.AbelianScheme.GeometricSemiabelianReductionDescent
import Langlands.AbelianScheme.FiniteFieldModel
import Langlands.GroupScheme.Torus.SplitReductiveProof

/-! # A common field of equivariance for a geometric split semiabelian presentation -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.GroupScheme.Tate.PrimeAdic
open scoped CategoryTheory.MonObj Padic

namespace Langlands.AbelianScheme.SplitSemiabelianPresentation

variable {F k : Type u} [Field F] [Field k] [Algebra F k]
  {J : CommGroupScheme (Spec (.of k))} (P : SplitSemiabelianPresentation J)

local notation "b" => Spec.map (CommRingCat.ofHom (algebraMap F k))
local notation "o" => Over.mk (𝟙 (Spec (CommRingCat.of k)))

/-- The inclusion of the split torus in the middle group. -/
abbrev toricHom : (splitTorus.commGroupScheme (Spec (.of k)) (ULift.{u} (Fin P.torusRank))).toGrp ⟶ J.toGrp :=
  CommGroupScheme.groupHom (P.torusIso.hom ≫ CommGroupScheme.kernelι P.quotientMap)

/-- The split model of the torus in a geometric presentation. -/
def toricModelIso (F : Type u) [Field F] [Algebra F k] :
    (splitTorus.commGroupScheme (Spec (.of k)) (ULift.{u} (Fin P.torusRank))).toGrp ≅
      (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap F k)))).mapGrp.obj
        (splitTorus (Spec (.of F)) (ULift.{u} (Fin P.torusRank))) :=
  (splitTorus.baseChangeIso _ (ULift.{u} (Fin P.torusRank))).symm

/-- The group isomorphism identifying the geometric abelian quotient with a chosen model. -/
def quotientModelIso {A : AbelianScheme (Spec (.of F))}
    (e : P.quotient ≅ (AbelianScheme.baseChange b).obj A) :
    P.quotient.toGrp ≅ (Over.pullback b).mapGrp.obj A.toGrp where
  hom := AbelianScheme.groupHom e.hom
  inv := AbelianScheme.groupHom e.inv
  hom_inv_id := congrArg AbelianScheme.groupHom e.hom_inv_id
  inv_hom_id := congrArg AbelianScheme.groupHom e.inv_hom_id

/-- Both arrows on Tate modules intertwine the actions from the indicated models for
all test endomorphisms over one finite extension. -/
def HasCompatibleTateActions {H : Grp (Over (Spec (.of F)))}
    (j : J.toGrp ≅ (Over.pullback b).mapGrp.obj H)
    {A : AbelianScheme (Spec (.of F))} (e : P.quotient ≅ (AbelianScheme.baseChange b).obj A)
    (ℓ : ℕ) [Fact ℓ.Prime] : Prop :=
  ∃ L : IntermediateField F k, Finite L ∧
    ∀ σ : Over.mk b ⟶ Over.mk b, σ.left ≫ Spec.map (CommRingCat.ofHom (algebraMap L k)) =
      Spec.map (CommRingCat.ofHom (algebraMap L k)) →
      (rationalMap o ℓ P.toricHom).comp (modelTateAction (P.toricModelIso F) ℓ σ) =
        (modelTateAction j ℓ σ).comp (rationalMap o ℓ P.toricHom) ∧
      (rationalMap o ℓ (CommGroupScheme.groupHom P.quotientMap)).comp (modelTateAction j ℓ σ) =
        (modelTateAction (P.quotientModelIso e) ℓ σ).comp
          (rationalMap o ℓ (CommGroupScheme.groupHom P.quotientMap))

theorem hasCompatibleTateActions [Finite F] [Algebra.IsAlgebraic F k]
    {H : Grp (Over (Spec (.of F)))} [Smooth H.X.hom] [QuasiCompact H.X.hom]
    [QuasiSeparated H.X.hom] (j : J.toGrp ≅ (Over.pullback b).mapGrp.obj H)
    {A : AbelianScheme (Spec (.of F))} (e : P.quotient ≅ (AbelianScheme.baseChange b).obj A)
    (ℓ : ℕ) [Fact ℓ.Prime] : P.HasCompatibleTateActions j e ℓ := by
  have : IsAffineHom (splitTorus (Spec (.of F)) (ULift.{u} (Fin P.torusRank))).X.hom := isAffineHom_splitTorus _ _
  have : Smooth A.toGrp.X.hom := A.smooth
  exact exists_finiteField_modelTateAction_pair (P.toricModelIso F) j (P.quotientModelIso e) ℓ
    P.toricHom (CommGroupScheme.groupHom P.quotientMap)

end Langlands.AbelianScheme.SplitSemiabelianPresentation

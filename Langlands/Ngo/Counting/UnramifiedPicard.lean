import Langlands.Ngo.Counting.PicardPoints
import Langlands.GroupScheme.IntegralModel.UnramifiedModelDescent
import Langlands.Galois.Local.SeparableUnramifiedCompletedValuation
import Langlands.BaseChange.Unitary.LangIntegralPointsStatement

/-! # Passage from unramified points to the completed local Picard quotient -/

noncomputable section
namespace Langlands.Ngo.Counting

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme GaloisPointComparison
open scoped _root_.CategoryTheory.MonObj
open LocalGalois.Separable LocalGalois.Separable.UnramifiedCompletion
open ValuativeRel BaseChange.Unitary Function

universe u

/-- Extend coefficients through the given embedding and take the class modulo
integral points over the completed field. -/
def unramifiedPicardClass {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (M : IntegralModel ↥𝒪[F] F T.toGrp) (i : inertiaFixedField F →ₐ[F] CompletedField F) :
    affinePoints T.toGrp (CommAlgCat.of F (inertiaFixedField F)) →* PicardPoints M (CompletedField F) :=
  (picardClass M (CompletedField F)).comp
    ((baseChangeCoeffEquiv F (CompletedField F) T.toGrp).symm.toMonoidHom.comp
      (affinePointMap T.toGrp (CommAlgCat.ofHom i)))

set_option maxHeartbeats 600000 in
/-- The completed quotient has unramified representatives. Its presentation by
unramified points has the expected integral kernel and respects Galois action. -/
def UnramifiedPicardStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F],
    let U := inertiaFixedField F
    let L := CompletedField F
    ∀ (i : U →ₐ[F] L), (∀ a, i a = ((fixedFieldEquiv F).symm a : CompletedField F)) →
      ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) [IsAffine T.X.left]
        [LocallyOfFiniteType T.X.hom] (M : IntegralModel ↥𝒪[F] F T.toGrp)
        [Smooth M.group.X.hom] [ConnectedSpace (integralSpecialFibre F M.group).X.left],
        let f := unramifiedPicardClass M i
        Function.Surjective f ∧
        (∀ b, f b = 1 ↔ (baseChangeCoeffEquiv F U T.toGrp).symm b ∈
          M.baseChangeUnramified.integralPoints) ∧
        ∀ (δ : Gal(U/F)),
          let τ := completedFieldAut F δ
          ∀ (hτ : ∀ z : L, τ z ∈ Set.range (algebraMap ↥𝒪[L] L) ↔ z ∈ Set.range (algebraMap ↥𝒪[L] L))
            (b), f (GaloisPoint.conjugate F U T.toGrp δ b) = picardAut M L τ hτ (f b)

end Langlands.Ngo.Counting

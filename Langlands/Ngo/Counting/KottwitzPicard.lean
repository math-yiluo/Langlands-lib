import Langlands.Ngo.Counting.UnramifiedPicard
import Langlands.GroupScheme.IntegralModel.TorusNeutral
import Langlands.Geometry.Building.Kottwitz.TorusMap

/-! # The completed neutral-model quotient and the geometric Kottwitz target -/

noncomputable section
namespace Langlands.Ngo.Counting

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme
open scoped _root_.CategoryTheory.MonObj
open LocalGalois.Separable LocalGalois.Separable.UnramifiedCompletion
open ValuativeRel Geometry.Building Geometry.Building.Kottwitz

universe u

set_option maxHeartbeats 900000 in
/-- The completed local Picard group for the relative identity component of a
bounded torus model is canonically the inertia coinvariants of cocharacters.
The unramified Kottwitz formula determines the isomorphism and it respects
the residual Galois action. -/
def KottwitzPicardStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F],
    let U := inertiaFixedField F
    let L := CompletedField F
    ∀ (i : U →ₐ[F] L), (∀ a, i a = ((fixedFieldEquiv F).symm a : CompletedField F)) →
      ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) (D : IntegralModel.BoundedTorusModel T),
        ∃! e : PicardPoints D.neutral L ≃* Multiplicative (TorusTarget F F T),
          (∀ b, e (unramifiedPicardClass D.neutral i b) = torusKottwitz F F T D.isTorus b) ∧
          ∀ (δ : Gal(U/F)),
            let τ := completedFieldAut F δ
            ∀ (hτ : ∀ z : L, τ z ∈ Set.range (algebraMap ↥𝒪[L] L) ↔
                z ∈ Set.range (algebraMap ↥𝒪[L] L)) (p),
              (e (picardAut D.neutral L τ hτ p)).toAdd =
                torusGammaRepresentation F U (SeparableClosure F) T δ (e p).toAdd

end Langlands.Ngo.Counting

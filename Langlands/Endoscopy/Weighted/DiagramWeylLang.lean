import Langlands.Endoscopy.Weighted.UnramifiedUnitLang
import Langlands.Endoscopy.Weighted.UnramifiedTwistComparison
import Langlands.Galois.Local.SeparableUnramifiedFrobenius

/-! # Realizing a Weyl action by an integral Frobenius coboundary -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme LocalGalois.Separable

universe u

/-- A common lift of arithmetic Frobenius for the diagram tori and groups. -/
def diagramFrobenius (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] : SeparableClosure F ≃ₐ[F] SeparableClosure F :=
  (exists_fixedField_arithmeticFrobenius F).choose.liftNormal (SeparableClosure F)

/-- A prescribed geometric Weyl action has a representative of the form
`g * (σ • g)⁻¹` with `g` integral over a finite unramified extension. -/
def DiagramWeylLangStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F],
    let σ := diagramFrobenius F
    let A := CommAlgCat.of F (SeparableClosure F)
    ∀ (H : GroupScheme (Spec (CommRingCat.of F))), IsConnectedReductive H →
    ∀ (M : IntegralModel ↥𝒪[F] F H), IsReductive M.group →
    ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) (t : T.toGrp ⟶ H),
    IsMaximalTorus t → ∀ Q : IntegralModel ↥𝒪[F] F T.toGrp, IsIntersectedModel t Q M →
    let U := (affinePointsTarget T.toGrp t A).range
    ∀ x : H.affinePoints A, U.map (MulAut.conj x).toMonoidHom = U →
      ∃ g ∈ unramifiedUnit M, ∀ a ∈ U,
        MulAut.conj (g * (σ • g)⁻¹) a = MulAut.conj x a

end Langlands.Endoscopy.Weighted

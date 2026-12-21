import Langlands.Endoscopy.Weighted.DiagramWeylLang
import Langlands.Endoscopy.Weighted.ToralConjugation

/-! # The conjugate torus of an unramified diagram -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme LocalGalois.Separable

universe u

/-- Descend the conjugate of an integral maximal torus from the
normalizer condition on one Frobenius lift. An automorphism preserving
the reference torus and fixing the conjugator restricts over `F`. -/
def DiagramConjugateTorusStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G : GroupScheme (Spec (CommRingCat.of F))}, IsConnectedReductive G →
    ∀ (M : IntegralModel ↥𝒪[F] F G), IsReductive M.group →
    ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) (t : T.toGrp ⟶ G),
    IsMaximalTorus t → ∀ Q : IntegralModel ↥𝒪[F] F T.toGrp, IsIntersectedModel t Q M →
    let K := SeparableClosure F
    let A := CommAlgCat.of F K
    let U := (affinePointsTarget T.toGrp t A).range
    let B := CommGroupScheme.baseChange (algebraBaseMap F K)
    ∀ g ∈ unramifiedUnit M,
      U.map (MulAut.conj (g * (diagramFrobenius F • g)⁻¹)).toMonoidHom = U →
      ∃ (S : CommGroupScheme (Spec (CommRingCat.of F))) (s : S.toGrp ⟶ G)
        (P : IntegralModel ↥𝒪[F] F S.toGrp) (c : B.obj S ≅ B.obj T),
        IsMaximalTorus s ∧ IsIntersectedModel s P M ∧
        IsSplitTorus ((GroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).obj
          S.toGrp) ∧ GeometricLie.ConjugatesTori K s t g c ∧
        ∀ (θ : Aut G) (α : Aut T.toGrp), t ≫ θ.asIso.hom = α.asIso.hom ≫ t →
          G.affinePointsTarget θ.asIso.hom A g = g →
          ∃ β : Aut S.toGrp, s ≫ θ.asIso.hom = β.asIso.hom ≫ s

end Langlands.Endoscopy.Weighted

import Langlands.Endoscopy.Weighted.DiagramWeylLang

/-! # Periodic integral representatives of a Weyl action -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme LocalGalois.Separable

universe u

/-- The conjugation action of an unramified integral point normalizing the
geometric points of a maximal torus with an intersected model is also induced
by an unramified integral point whose inverse has a periodic Frobenius defect
for `diagramFrobenius`. -/
def DiagramWeylPeriodicStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F],
    let σ := diagramFrobenius F
    let A := CommAlgCat.of F (SeparableClosure F)
    ∀ (H : GroupScheme (Spec (CommRingCat.of F))), IsConnectedReductive H →
    ∀ (M : IntegralModel ↥𝒪[F] F H), IsReductive M.group →
    ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) (t : T.toGrp ⟶ H),
    IsMaximalTorus t → ∀ Q : IntegralModel ↥𝒪[F] F T.toGrp, IsIntersectedModel t Q M →
    let U := (affinePointsTarget T.toGrp t A).range
    ∀ n ∈ unramifiedUnit M, U.map (MulAut.conj n).toMonoidHom = U →
      ∃ c ∈ unramifiedUnit M, PeriodicDefect σ c⁻¹ ∧
        ∀ a ∈ U, MulAut.conj c a = MulAut.conj n a

end Langlands.Endoscopy.Weighted

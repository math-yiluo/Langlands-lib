import Langlands.Endoscopy.Weighted.DiagramWeylLang

/-! # Periodic representatives from a toral Frobenius product -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme LocalGalois.Separable

universe u

/-- Let `n` be an unramified integral point normalizing the geometric points `U` of a maximal
torus with an intersected model, and suppose that for some `d > 0` the Frobenius product
`(fun x => σ • x * n⁻¹)^[d] 1 = (n σ(n) ⋯ σ^(d-1)(n))⁻¹` lies in `U`, where
`σ = diagramFrobenius F`. Then the conjugation action of `n` on `U` is induced by an unramified
integral point whose inverse has a periodic Frobenius defect. -/
def DiagramWeylCompletedStatement : Prop :=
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
    ∀ d : ℕ, 0 < d → (fun x => (σ • x) * n⁻¹)^[d] 1 ∈ U →
      ∃ c ∈ unramifiedUnit M, PeriodicDefect σ c⁻¹ ∧
        ∀ a ∈ U, MulAut.conj c a = MulAut.conj n a

end Langlands.Endoscopy.Weighted

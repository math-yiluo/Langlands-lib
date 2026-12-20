import Langlands.Endoscopy.Weighted.DiagramTorsionLift
import Langlands.Endoscopy.Weighted.UnramifiedTwistComparison
import Langlands.Geometry.Building.ReductiveModelTorus

/-! # An integral maximal torus for the endoscopic torsion point -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme CharZeroLocalField Langlands.Geometry.Building LocalGalois.Separable

universe u

/-- The adjoint action of the endoscopic coordinate descends through its
central Galois discrepancy. An integral maximally split maximal torus in
the neutral fixed group is maximal in the ambient group and contains ε. -/
def DiagramEpsilonTorusStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {H : GroupScheme (Spec (CommRingCat.of F))}, IsConnectedReductive H →
    ∀ M : IntegralModel ↥𝒪[F] F H, IsReductive M.group →
    let A := CommAlgCat.of F (SeparableClosure F)
    let Γ := SeparableClosure F ≃ₐ[F] SeparableClosure F
    ∀ ε ∈ unramifiedUnit M, DiagramTorsion (residueChar F) ε →
    (∀ σ : Γ, (σ • ε) * ε⁻¹ ∈ Subgroup.center (H.affinePoints A)) →
    ∃ α : Aut H, (∀ x, H.affinePointsTarget α.asIso.hom A x = ε * x * ε⁻¹) ∧
      (∃ f : M.Hom M α.asIso.hom, IsIso f.hom) ∧ DiagramTorsion (residueChar F) α ∧
      ∃ (D : GroupScheme (Spec (CommRingCat.of F))) (i : D ⟶ H)
        (N : IntegralModel ↥𝒪[F] F D), IsConnectedFixed α i ∧
        IsConnectedReductive D ∧ IsIntersectedModel i N M ∧
        ∃ (T : CommGroupScheme (Spec (CommRingCat.of F))) (t : T.toGrp ⟶ D)
          (Q : IntegralModel ↥𝒪[F] F T.toGrp),
          IsMaximallySplitMaximalTorus t ∧ IsMaximalTorus (t ≫ i) ∧
          IsIntersectedModel t Q N ∧ IsIntersectedModel (t ≫ i) Q M ∧
          IsSplitTorus ((GroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).obj
            T.toGrp) ∧ ∃ b ∈ unramifiedUnit Q, DiagramTorsion (residueChar F) b ∧
            affinePointsTarget T.toGrp (t ≫ i) A b = ε


end Langlands.Endoscopy.Weighted

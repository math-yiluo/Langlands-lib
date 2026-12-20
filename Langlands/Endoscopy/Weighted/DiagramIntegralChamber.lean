import Langlands.Endoscopy.Weighted.DiagramStandardLevi
import Langlands.Geometry.Building.ReductiveModelTorus
import Langlands.GroupScheme.IntegralModel.UnramifiedModelDescent

/-! # A rational chamber for a prescribed integral maximal torus -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme LocalDuality Langlands.Geometry.Building Langlands.LocalGalois.Separable

/-- For a maximally split maximal torus with reductive model, choose a
rational Borel in the parabolic specified by a rational cocharacter, and
absolute simple roots for that Borel. -/
def DiagramIntegralChamberStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {D : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom D.X.hom]
    [LocallyOfFiniteType D.X.hom]
    (N : LocalFieldIntegralModel F D), IsReductive N.group →
    ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) (t : T.toGrp ⟶ D)
      (Q : LocalFieldIntegralModel F T.toGrp),
      IsMaximallySplitMaximalTorus t → IsReductive Q.group → Nonempty (Q.Hom N t) →
      IsQuasiSplit D ∧
      IsSplitTorus ((GroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).obj T.toGrp) ∧
      ∀ ν : cocharacterLattice T,
        ∃ (reg : cocharacterLattice T) (B : GroupScheme (Spec (CommRingCat.of F))) (b : B ⟶ D),
          IsGeometricBorelSubgroup b ∧
          (Dynamic.parabolic (CommGroupScheme.groupHom reg ≫ t)).IsRepresentedBy b ∧
          SubgroupFunctor.range t ≤ SubgroupFunctor.range b ∧
          SubgroupFunctor.range b ≤ Dynamic.parabolic (CommGroupScheme.groupHom ν ≫ t) ∧
          ∃ (d : GaloisPinningData F (SeparableClosure F) D) (e : T ≅ d.torus),
            CommGroupScheme.groupHom e.hom ≫ d.inclusion = t ∧
            (∀ σ, d.galoisAction σ = (pinningStar d σ).val) ∧
            let push := fun χ : cocharacterLattice T => cocharacterLattice.baseChange
              (algebraBaseMap F (SeparableClosure F)) d.torus (χ ≫ e.hom)
            ∀ i ∈ (pinningDatum d).simple,
              0 < (pinningDatum d).datum.root' i (push reg) ∧
              0 ≤ (pinningDatum d).datum.root' i (push ν)

end Langlands.Endoscopy.Weighted

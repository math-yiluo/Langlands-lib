import Langlands.Endoscopy.Weighted.UnipotentPushforward
import Langlands.GroupScheme.Lie.ElementCentralizer
import Langlands.GroupScheme.Torus.Maximal

/-! # Lie change of variables at a smooth model with integral cocharacter -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry MeasureTheory GroupScheme
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie ENNReal

attribute [local instance] unipotentPointTop unipotentPointMeasurable lieSpaceTop lieSpaceMeasurable

universe u

/-- Change of variables in the radical integral for a regular toral element
of the Levi. The two Haar measures give mass one to the respective integral
subsets for the smooth model. -/
def ParahoricRadicalStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffineHom G.X.hom],
    IsConnectedReductive G →
    ∀ (M : GroupScheme.IntegralModel ↥𝒪[F] F G) [Smooth M.group.X.hom]
      (χ : (GroupScheme.Gm (Spec (CommRingCat.of ↥𝒪[F]))).toGrp ⟶ M.group)
      [IsAffineHom (M.cellLevi χ).X.hom]
      [IsAffineHom (Dynamic.Affine.unipotentScheme (M.genericCocharacter χ)).X.hom]
      (z : RationalLie.Space (M.cellLevi χ)),
    (∃ (T : CommGroupScheme (Spec (CommRingCat.of F))) (j : T.toGrp ⟶ G),
      IsMaximalTorus j ∧ (Lie.elementCentralizer G (leviLie M χ z).toMul).IsRepresentedBy j) →
    ∀ (du : Measure (IntegralModel.subgroupFunctorPoints
        (Dynamic.unipotent (M.genericCocharacter χ)))) [du.IsHaarMeasure],
    du {t | (t : rationalPoints G) ∈ M.integralPoints} = 1 →
    ∀ (dN : Measure (unipotentLie M χ)) [dN.IsAddHaarMeasure],
    dN {N | (N : RationalLie.Space G) ∈ RationalLie.lattice M} = 1 →
    ∀ (l : rationalPoints (M.cellLevi χ)),
      let Z := leviLie M χ (l⁻¹ • z)
      let N := fun t : IntegralModel.subgroupFunctorPoints
        (Dynamic.unipotent (M.genericCocharacter χ)) => (t : rationalPoints G)⁻¹ • Z - Z
      Continuous N ∧ Set.BijOn N Set.univ (unipotentLie M χ : Set (RationalLie.Space G)) ∧
      ∀ φ : RationalLie.Space G → ℝ≥0∞, Measurable φ →
        ∫⁻ t, φ (N t) ∂du =
          ENNReal.ofReal (lieDiscriminantFactor F z / lieDiscriminantFactor F (leviLie M χ z)) *
            ∫⁻ n, φ n ∂dN

end Langlands.Endoscopy.Weighted

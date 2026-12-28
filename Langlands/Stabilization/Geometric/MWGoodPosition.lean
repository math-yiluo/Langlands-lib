import Langlands.Stabilization.Geometric.MWOrdinaryHyperspecial
import Langlands.BruhatTits.SpecialCompact.HyperspecialAdjointPositionStatement

/-! # Choosing the ambient transporters in good position -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.GroupScheme Langlands.BruhatTits.SpecialCompact

namespace Langlands.Stabilization

open Descent.GeometricCoefficients Langlands.Stabilization.Geometric

namespace Descent.GeometricCoefficients.Input

variable {F : Type} [Field F] [NumberField F]

/-- The conjugate of the subgroup by `g` is the group of integral points of a
hyperspecial model in good position relative to `i`. -/
def Positioned {v : FinitePlace F}
    {G : GroupScheme (Spec (CommRingCat.of (AtPlace F (.inr v))))}
    {A : CommGroupScheme (Spec (CommRingCat.of (AtPlace F (.inr v))))}
    (i : A.toGrp ⟶ G) (K : Subgroup (rationalPoints G)) (g : rationalPoints G) : Prop :=
  letI : ValuativeRel (AtPlace F (.inr v)) := FiniteCompletion.valuativeRel v
  letI : IsNonarchimedeanLocalField (AtPlace F (.inr v)) :=
    FiniteCompletion.isNonarchimedeanLocalField v
  ∃ M : LocalFieldIntegralModel (AtPlace F (.inr v)) G,
    IsHyperspecialModelInGoodPosition M i ∧
      MulAut.conj g '' (K : Set _) = (M.integralPoints : Set _)

end Descent.GeometricCoefficients.Input

open Descent.GeometricCoefficients.Input

attribute [local instance] localAffine localSchemeAffine localTopology

/-- At the added places the two levels can independently be put in good
position. For any such choices, the transporter admits a right correction
stabilizing the first level and giving the prescribed action in those
coordinates, with pullback of the normalized ambient units. -/
def MWGoodPositionStatement : Prop :=
  HyperspecialAdjointPositionStatement.{0} → HyperspecialUnitStatement.{0,0} →
  HarmonicAnalysis.AdjointInnerHaarStatement.{0} →
  ∀ {F : Type} [Field F] [NumberField F] {V W : Finset (Place F)}
    (B C : Input F V) (e : B.X = C.X)
    (D : ∀ v : ↥(added V W), UnitPlace v.val (localGroup B.X v.val))
    (A : ∀ v : ↥(added V W), CommGroupScheme (Spec (CommRingCat.of (AtPlace F (.inr v.val)))))
    (i : ∀ v, (A v).toGrp ⟶ localGroup B.X v.val), (∀ v, IsSplitSubtorus (i v)) →
    let K := fun v : ↥(added V W) => (B.levels v.val (outside v)).val.K
    let K' := fun v : ↥(added V W) => C.levelIn B.X e.symm v.val (outside v)
    (∃ g h : ∀ v : ↥(added V W), rationalPoints (localGroup B.X v.val),
      ∀ v, Positioned (i v) (K v) (g v) ∧ Positioned (i v) (K' v) (h v)) ∧
    ∀ g h : ∀ v : ↥(added V W), rationalPoints (localGroup B.X v.val),
    (∀ v, Positioned (i v) (K v) (g v) ∧ Positioned (i v) (K' v) (h v)) →
    ∀ m : ∀ v, rationalPoints (D v).adj,
    (∀ v, (D v).hp.innerAction.act (m v) '' (K v : Set _) = (K' v : Set _)) →
    ∃ c : ∀ v, rationalPoints (D v).adj,
      (∀ v, (D v).hp.innerAction.act (c v) '' (K v : Set _) = (K v : Set _)) ∧
      ∀ v,
        let U := ambientUnits B C e D m c v
        let y := (h v ≫ (D v).p.hom.hom) * (m v * c v) * (g v ≫ (D v).p.hom.hom)⁻¹
        (∀ (Z : Over (Spec (CommRingCat.of (AtPlace F (.inr v.val))))) (z : Z ⟶ (A v).X),
          (D v).hp.innerAction.act ((D v).adj.constantPoint y Z) (z ≫ (i v).hom.hom) =
            z ≫ (i v).hom.hom) ∧
        U.Carries ∧ ∀ z, U.second (U.act z) = U.first z

end Langlands.Stabilization

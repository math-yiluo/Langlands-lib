import Langlands.Endoscopy.Weighted.LabelMass
import Langlands.Endoscopy.Weighted.TameCentralizers
import Langlands.Endoscopy.Weighted.TameEquivariance
import Langlands.Endoscopy.Weighted.TameQuotient
import Langlands.Endoscopy.Weighted.ToralAlgorithm

/-! # Reconstructing centralizer actions and masses from a graded label -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct NNReal
open Langlands.GroupScheme Langlands.Endoscopy.Nonstandard Langlands.Ngo.Nonstandard

namespace Langlands.Endoscopy.Weighted

open LocalGalois.Separable

universe u v w s t

/-- Under the tame operator, grading equivariance and toral algorithm statements,
the residue label gives the integral character action and the mass of the positive subgroup. -/
def LabelLatticeActionStatement {D : BasedDatum.{u,v,w}} (S : Set D.I)
    {Γ : Type*} [Group Γ] (ρ : Γ →* D.datum.Aut)
    {k : Type t} [Field k] [Finite k] {F : Type s} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} (P : TameGrading B)
    (π : Gal(SeparableClosure F/F) →* Γ) (π₀ : Gal(AlgebraicClosure k/k) →* Γ)
    (X : ToralPoint D B.tameField) (l : ToralLabel D (AlgebraicClosure k))
    {T : CommGroupScheme (Spec (CommRingCat.of F))} (e : D.X ≃ₗ[ℤ] geometricCharacters T) : Prop :=
  TameOperatorStatement.{s,t} → TameEquivarianceStatement.{s,t} →
  ToralAlgorithmStatement.{u,v,w,s,t} → IsUnit (Nat.card D.datum.weylGroup : AlgebraicClosure k) →
  B.MatchesQuotient π π₀ → HasToralLabel P.graded X l →
  ToralChart S ρ π (B.geometricPoint X) e →
    let a := fun (τ : TameOperator k) (w : leviWeyl D S) =>
      w.val * (ρ (π₀ τ.gamma)).weightEquiv
    (∀ τ : TameOperator k, ∃! w : leviWeyl D S, changeLabel (a τ w) τ.onGrade l = l) ∧
    (∀ (τ : TameOperator k) (g : Gal(SeparableClosure F/F)) (σ : Gal(B.tameField/F)),
      τ.Realizes B σ → (∀ x : B.tameField, g x.val = (σ x).val) →
      ∀ w : leviWeyl D S, changeLabel (a τ w) τ.onGrade l = l ↔
        latticeAction e g = (a τ w).toLinearMap) ∧
    Set.range (fun g : separableInertia F => latticeAction e g.val) = labelInertia S l ∧
    torusInertiaFixed e = labelInertiaFixed S l ∧ reductionMass e = labelMass S l ∧
    ∀ z, HasOrbitLabel P.graded (toralOrbit S X) z → reductionMass e = labelOrbitMass z

end Langlands.Endoscopy.Weighted

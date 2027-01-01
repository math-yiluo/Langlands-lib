import Langlands.Endoscopy.Transfer.UnitLemma.IntegralJordan
import Langlands.Endoscopy.Transfer.UnitLemma.Levi
import Langlands.Endoscopy.Weighted.IntegralFixed
import Langlands.GroupScheme.IntegralModel.UnramifiedSpecialStabilizerStatement
import Langlands.Geometry.Building.SplitIntegralPinningSpecialStabilizer
import Langlands.Geometry.Building.SplitIntegralPinningOfRoots

/-! # The hyperspecial subgroup of a twisted connected centralizer -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Transfer.UnitLemma

open GroupScheme GroupScheme.GaloisPointComparison CharZeroLocalField LocalGalois.Separable
open SimultaneousTransfer Spherical Weighted Langlands.Geometry.Building
open scoped SimultaneousTransfer.PointInstances

universe u v

/-- Waldspurger §§5.5 and 5.7(i) in the source chart, with the model
extension at the torsion point as provided by integral Jordan decomposition. -/
def TwistedPositionStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {α : G ≅ G} (D : Source α) (U : SourceLevel D) (M : SourceHyperspecial U),
    WaldspurgerGroupBound F G →
    ∀ {A : Type v} [Group A] [TopologicalSpace A] (i : rationalPoints G →* A)
      (j : rationalPoints G → A), TwistedRealization (rationalTwist α) i j →
    ∀ ξ ∈ U.K, (∃ m : ℕ, 0 < m ∧ (residueChar F).Coprime m ∧ j ξ ^ m = 1) →
    (∃ e : M.model.Hom M.model (adjointAt α ξ).hom, IsIso e.hom) →
    let B := rationalTwist α
    let σ := Aut.of (adjointAt α ξ)
    (∃ (C : GroupScheme (Spec (CommRingCat.of F))) (k : C ⟶ G), IsConnectedFixed σ k) ∧
    ∀ (C : GroupScheme (Spec (CommRingCat.of F))) (k : C ⟶ G), IsConnectedFixed σ k →
    IsClosedSubgroup k ∧ IsQuasiSplit C ∧ ∃ hC : IsConnectedReductive C,
      letI : IsAffineHom C.X.hom := hC.isAffineHom
      let l := rationalPoints.map k
      WaldspurgerGroupBound F C ∧
      (∃ (N : IntegralModel ↥𝒪[F] F C) (e : N.Hom M.model k),
        IsReductive N.group ∧ IsClosedSubgroup e.hom ∧
        N.integralPoints = U.K.toSubgroup.comap l ∧
        ∃ (I : Type u) (_ : Fintype I) (_ : DecidableEq I)
          (t : (SplitIntegralPinning.coordTorus (inertiaFixedField F) I).toGrp ⟶
            baseChanged F (inertiaFixedField F) C),
          IsMaximalSplitTorus t ∧ IsMaximalTorus t ∧
          ∃ (_ : Mono t.hom.hom.left) (P : SplitIntegralPinning (MaximalUnramified.valuation F) t),
            P.K = N.baseChangeUnramified.integralPoints) ∧
      ∀ x, B.conj x ξ ∈ U.K ↔
        ∃ (d : rationalPoints C) (a : rationalPoints G), a ∈ U.K ∧ x = l d * a ∧
          B.conj x ξ = B.conj a ξ

end Langlands.Endoscopy.Transfer.UnitLemma

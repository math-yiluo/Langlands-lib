import Langlands.Representation.Intertwining.PQIntegralIntertwiningStatements

/-! # Opposite intertwining operators and involutions -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.CoTempered
open GroupScheme Aubert.General Aubert.General.RepresentedParabolic
universe u v
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency.types false

/-- For a regular coefficient, the two opposite inductions have a nonzero
intertwiner compatible with the given actions on sections. -/
def InitialComponentIntegralStatement : Prop :=
  ∀ (k : Type u) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] [T2Space k]
    (G : GroupScheme (Spec (CommRingCat.of k))) (hG : IsConnectedReductive G),
    haveI := hG.isAffineHom
    letI : TopologicalSpace (rationalPoints G) := RationalPointFamily.pointTopology
    ∀ [LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)]
      (P M N Q U : GroupScheme (Spec (CommRingCat.of k)))
      (p : P ⟶ G) (l : M ⟶ P) (r : N ⟶ P)
      (hp : IsParabolicSubgroup p) (hl : IsRationalLeviSubgroup l)
      (hr : LeviSubgroup.IsGeometricUnipotentRadical r)
      (hmul : IsIso (subgroupMultiplication l r))
      (q : Q ⟶ G) (lQ : M ⟶ Q) (rQ : U ⟶ Q)
      (hq : IsParabolicSubgroup q) (hlQ : IsRationalLeviSubgroup lQ)
      (hrQ : LeviSubgroup.IsGeometricUnipotentRadical rQ)
      (hmulQ : IsIso (subgroupMultiplication lQ rQ)),
      l ≫ p = lQ ≫ q → pointImage p ⊓ pointImage q = pointImage (l ≫ p) →
      ∀ (A : CommGroupScheme (Spec (CommRingCat.of k))) (a : A.toGrp ⟶ M),
        IsSplitComponent a →
        letI := leviPointTopology l hl
        ∀ (σ : SmoothRep.{0,u,v} ℂ (rationalPoints M)), Nontrivial σ →
          IsPQRegular p l r hp hr hl hmul q lQ rQ hq hrQ hlQ hmulQ a σ →
          ∀ θ : rationalPoints G ≃ₜ* rationalPoints G, Function.Involutive θ →
            (∀ x, x ∈ pointImage p ↔ θ x ∈ pointImage p) →
            (∀ x, x ∈ pointImage q ↔ θ x ∈ pointImage q) →
            (∀ x, x ∈ pointImage (rQ ≫ q) ↔ θ x ∈ pointImage (rQ ≫ q)) →
            let X := (leviInductionFunctor p l r hp hr hl hmul).obj σ
            let Y := (leviInductionFunctor q lQ rQ hq hrQ hlQ hmulQ).obj σ
            let ev := Induction.eval (pointImage p) (inducingRepresentation
              (isSemidirectDecomposition_pointImage p l r hp.isClosedSubgroup hr hmul)
              (isClosed_pointImage_comp p r hp.isClosedSubgroup hr.1.isClosedSubgroup)
              (SmoothRep.pullback (leviPointsEquiv p l hp hl).symm σ))
            let ew := Induction.eval (pointImage q) (inducingRepresentation
              (isSemidirectDecomposition_pointImage q lQ rQ hq.isClosedSubgroup hrQ hmulQ)
              (isClosed_pointImage_comp q rQ hq.isClosedSubgroup hrQ.1.isClosedSubgroup)
              (SmoothRep.pullback (leviPointsEquiv q lQ hq hlQ).symm σ))
            ∀ (T : σ →ₗ[ℂ] σ) (S : X →ₗ[ℂ] X) (R : Y →ₗ[ℂ] Y), Function.Involutive T →
              (∀ f x, ev (S f) x = T (ev f (θ x))) → (∀ f x, ew (R f) x = T (ew f (θ x))) →
              ∃ J : X.representation.IntertwiningMap Y.representation,
                J ≠ 0 ∧ ∀ f, J (S f) = R (J f)

end Langlands.Endoscopy.CoTempered

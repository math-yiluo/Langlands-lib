import Langlands.Representation.Aubert.Twisted.StableChart
import Langlands.Representation.Aubert.General.RepresentedSameLeviGenericIntertwinerStatement

/-! # Lifting generic opposite induction across a component group -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.CoTempered
open GroupScheme Aubert.General Aubert.General.RepresentedParabolic
open Aubert.Twisted Aubert.Twisted.IndexTwo Plancherel
universe u v
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency.types false

/-- A principal open set of twists on the connected Levi suffices for every
extension of the twisted coefficient to the full Levi. -/
def InitialComponentLiftStatement : Prop :=
  ∀ (k : Type u) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] [T2Space k]
    (G : GroupScheme (Spec (CommRingCat.of k))) (hG : IsConnectedReductive G),
    haveI := hG.isAffineHom
    letI : TopologicalSpace (rationalPoints G) := RationalPointFamily.pointTopology
    ∀ [LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)]
      (P M N Q U : GroupScheme (Spec (CommRingCat.of k)))
      (p : P ⟶ G) (l : M ⟶ P) (r : N ⟶ P)
      (hp : IsParabolicSubgroup p) (hl : IsRationalLeviSubgroup l)
      (_hr : LeviSubgroup.IsGeometricUnipotentRadical r)
      (_hmul : IsIso (subgroupMultiplication l r))
      (q : Q ⟶ G) (lQ : M ⟶ Q) (rQ : U ⟶ Q)
      (_hq : IsParabolicSubgroup q) (_hlQ : IsRationalLeviSubgroup lQ)
      (_hrQ : LeviSubgroup.IsGeometricUnipotentRadical rQ)
      (_hmulQ : IsIso (subgroupMultiplication lQ rQ)),
      l ≫ p = lQ ≫ q → pointImage p ⊓ pointImage q = pointImage (l ≫ p) →
      letI := leviPointTopology l hl
      haveI := leviPoints_nonarchimedeanGroup p l hp hl
      ∀ (σ : SmoothRep.{0,u,max u v} ℂ (rationalPoints M)), σ.IsIrreducible → σ.IsAdmissible →
        ∃ f : MvPolynomial (Fin (rationalImageRank M)) ℂ, f ≠ 0 ∧
          ∀ ψ ∈ rationalUnramifiedPrincipalOpen M hl.isConnectedReductive f,
            ∀ {Z : Type u} [Group Z] [TopologicalSpace Z] [LocallyCompactSpace Z]
              [NonarchimedeanGroup Z] {K : OpenSubgroup Z} [LocallyCompactSpace K.toSubgroup]
              [NonarchimedeanGroup K.toSubgroup] (D : IndexTwo K.toSubgroup)
              {H : Subgroup Z} (R S : IndexTwo.Parabolic K H) (_hε : D.ε ∈ H)
              (e : rationalPoints G ≃ₜ* K.toSubgroup)
              (_hp : ∀ x, x ∈ pointImage p ↔ e x ∈ R.P.subgroupOf K.toSubgroup)
              (hm : ∀ x, x ∈ pointImage (l ≫ p) ↔ e x ∈ H.subgroupOf K.toSubgroup)
              (_hn : ∀ x, x ∈ pointImage (r ≫ p) ↔ e x ∈ R.U.subgroupOf K.toSubgroup)
              (_hq : ∀ x, x ∈ pointImage q ↔ e x ∈ S.P.subgroupOf K.toSubgroup)
              (_hu : ∀ x, x ∈ pointImage (rQ ≫ q) ↔ e x ∈ S.U.subgroupOf K.toSubgroup)
              (A : SmoothRep.{0,u,max u v} ℂ H),
              let c := Parabolic.chartLevi e (leviPointsEquiv p l hp hl) hm
              Nonempty ((chartRestriction c).obj A ≅
                σ.twist ψ.val.toMonoidHom (unramifiedCharacter_isOpen_ker _ ψ)) →
              Nonempty (R.ind A ≅ S.ind A)

end Langlands.Endoscopy.CoTempered

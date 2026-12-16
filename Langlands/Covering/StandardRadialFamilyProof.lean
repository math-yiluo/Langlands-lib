import Langlands.Covering.StandardRadialFamilyStatement
import Langlands.Covering.PositiveLeviFamilyProof

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory NumberField
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped Classical CategoryTheory.MonObj ContDiff Manifold NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.InfiniteAdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.Automorphic.GroupSchemeFunctions

set_option maxHeartbeats 2600000
attribute [local instance] StandardParabolicFamily.isClosedImmersion_p StandardParabolicFamily.closedU
  StandardParabolicFamily.affineU StandardParabolicFamily.affineP

/-- Transfer the same ideal through the radical average before passing to the Levi. -/
theorem standardRadialFamily : StandardRadialFamilyStatement.{u, v} := by
  intro F _ _ G _ _ _ P J d hG hcG E _ _ _ π σ hπ L B φ hφ hR I hI hAnn
  have aux : ∀ (hc : IsClosed (AdelicSubgroupPoints.adelicPoints F G
      (standardUnipotent P.i P.ν J.val) : Set (AdelicGroupPoints F G)))
      (j : AdelicSubgroupPoints.adelicPoints F G (standardUnipotent P.i P.ν J.val) →* E),
      IsUnipotentLift π σ _ j →
      FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun p : B × E =>
        fun x : (positiveCentralTorusPoints P.T P.i (P.l J ≫ P.p J)).comap π =>
          coverQuotientConstantTerm hc j (φ p.1) (x.val * p.2))) := by
    rw [← P.range_radical_eq_standardUnipotent J]
    intro hc j hj
    let rad := P.iU J ≫ P.p J
    let C := fun b => coverSubgroupConstantTerm rad j (φ b)
    have hU := P.isUnipotentRadical J
    have hl := (P.isCompatible J).levi
    have hM := hl.isConnectedReductive
    let : IsAffineHom (P.M J).X.hom := hM.isAffineHom
    let : IsAffine (P.M J).X.left := isAffine_of_isAffineHom (P.M J).X.hom
    let : IsAffineHom P.T.toGrp.X.hom := P.maximalSplit.1.1.isAffineHom
    let : IsAffine P.T.toGrp.X.left := isAffine_of_isAffineHom P.T.toGrp.X.hom
    let : IsClosedImmersion (P.l J).hom.hom.left := hl.isClosedSubgroup
    let : IsClosedImmersion (P.l J ≫ P.p J).hom.hom.left := by
      change IsClosedImmersion ((P.l J).hom.hom.left ≫ (P.p J).hom.hom.left)
      infer_instance
    have hQ := AdelicSubgroupPoints.compactSpace_rationalQuotient_range_unipotent F rad
      hU.1.smooth hU.1.connectedSpace hU.1.isUnipotent
    have hr (b : B) (a : AdelicSubgroupPoints.rationalSubgroup F G (SubgroupFunctor.range rad))
        (e : E) : φ b (j a.val * e) = φ b e := by
      have ha := (mem_rationalSubgroup_range_iff rad a.val).mp a.property
      rw [hj.rational a.val (rationalImage_le_rationalSubgroup rad ha)]
      exact hR b _ ⟨_,rfl⟩ e
    have hC (b : B) := coverConstantTermDifferentiation F G (P.U J) rad hQ E π d hG hcG hπ
      j hj.continuous (φ b) (hφ b) (hr b)
    have hs (b : B) : IsSmoothFunction π (C b) := (hC b).choose
    let m := hM.smoothDimension_spec
    obtain ⟨A, hA, hzero⟩ := coverLeviCenterAnnihilation F G (P.P J) (P.M J) (P.U J)
      (P.p J) (P.iU J) (P.l J) P.connectedReductive (P.isCompatible J).parabolic hU hl
      (hl.isIso_subgroupMultiplication_of_radical hU) d _ hG m hcG E π hπ j hj.continuous hj.lift I hI
    refine positiveLeviFamily F G (P.M J) P.T (P.l J ≫ P.p J) (P.torus J) P.i (P.torus_comp J)
      P.maximalSplit.1.1 hM d _ hG m hcG E π hπ B C hs A hA ?_
    intro b z hz
    funext y
    apply hzero z hz _ ((hs b).rightTranslate hπ y)
    · intro a e
      have hInv := (coverConstantTermContinuity F G (P.U J) rad hQ E j hj.continuous
        (φ b) (hφ b).1 (hr b)).2
      change C b ((j a * e) * y) = C b (e * y)
      rw [mul_assoc]
      exact hInv _ _
    · intro w hw
      funext e
      rw [coverEnvelopingValue_rightTranslate_center hcG P.connectedReductive hπ (hs b)]
      have hdiff : coverEnvelopingValue hcG (hs b) w.val =
          coverSubgroupConstantTerm rad j (coverEnvelopingValue hcG (hφ b) w.val) :=
        (hC b).choose_spec.1 w.val
      rw [hdiff, hAnn b w hw]
      simp [coverSubgroupConstantTerm]
  exact aux (StandardConstantTerm.isClosed_adelicPoints_standardUnipotent F G P.i P.ν J.val)
    (L.lift J) (L.isLift J)

end Langlands.Covering.CentralCover

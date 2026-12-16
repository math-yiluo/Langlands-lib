import Langlands.Representation.RealReductive.VoganMixedInduction
import Langlands.Representation.RealReductive.VoganCoinductionDeterminant
import Langlands.Representation.RealReductive.Vogan.ThetaParabolicTensor
import Langlands.Representation.RealReductive.Vogan.RealParabolicInductionAdjoint
import Langlands.Representation.RealReductive.CuspidalStagesPairModule

/-! # The direct inducing coefficient for a real parabolic in a theta-stable Levi -/

noncomputable section
namespace Langlands.RealReductive.VoganThetaParabolic
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
universe u v w z
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (Q : VoganThetaParabolic R) (P : ParabolicPair Q.levi.group)

def mixedInflate (W : ModuleRep.{v,u,w} P.realParabolicPair) :=
  W.restrictAlong (Q.mixedProjection P) (Q.mixedProjection_isGeometric P)

/-- Inflation on the coefficient and coinduced module preserves adjunction. -/
theorem mixedInflate_adjoint {W : ModuleRep.{v,u,w} P.realParabolicPair}
    {V : ModuleRep.{v,u,w} Q.levi.group.harishChandraPair} {c : V.Space →ₗ[ℂ] W.Space}
    (h : ModuleRep.IsRightAdjointValue P.realParabolicPairInclusion W V c) :
    ModuleRep.IsRightAdjointValue (Q.mixedInclusion P) (Q.mixedInflate P W) (Q.inflate V) c := by
  apply Q.mixedAdjoint_of_real P
  · have hV (X : Q.levi.group.complexLieAlgebra) :
        (Q.onLevi (Q.inflate V)).lieAction X = V.lieAction X :=
      congrArg V.lieAction (Q.projection_leviToLie X)
    have hW (X : P.complexParabolicLie) :
        (Q.onRealParabolic P (Q.mixedInflate P W)).lieAction X = W.lieAction X :=
      congrArg W.lieAction (Q.mixedProjection_section P X)
    refine ⟨h.1,h.2.1,?_,?_⟩
    · intro X x
      rw [hV,hW]
      exact h.2.2.1 X x
    · intro T f hk hl
      obtain ⟨g,⟨hg,eg⟩,hu⟩ := h.2.2.2 T f hk (fun X x => by rw [← hW]; exact hl X x)
      refine ⟨g,⟨⟨hg.1,?_⟩,eg⟩,?_⟩
      · intro X x
        rw [hV]
        exact hg.2 X x
      · rintro g' ⟨⟨hg'K,hg'L⟩,eg'⟩
        refine hu g' ⟨⟨hg'K,fun X x => ?_⟩,eg'⟩
        rw [← hV]
        exact hg'L X x
  · intro N x
    change V.Space at x
    have hv : Q.projection N.val = 0 := N.prop
    have hw : Q.mixedProjectionLie P (Q.mixedNil P N) = 0 := Subtype.ext hv
    change c (V.lieAction (Q.projection N.val) x) =
      W.lieAction (Q.mixedProjectionLie P (Q.mixedNil P N)) (c x)
    rw [hv,hw,map_zero,map_zero,LinearMap.zero_apply,LinearMap.zero_apply,map_zero]

local instance : FiniteDimensional ℂ Q.nilModule.Space := by
  change FiniteDimensional ℂ Q.nilradical
  infer_instance

theorem mixedTangent_one (γ : ℝ → P.zeroLevi.maximalCompact) (X : Q.mixedLie P)
    (h : (Q.mixedPair P).IsTangent γ X) : γ 0 = 1 := by
  obtain ⟨_,⟨_,h,_⟩,_⟩ := h
  exact h.1

/-- Inflate the real parabolic coefficient, then twist by the determinant
of the full theta-stable nilradical restricted to the inverse image. -/
def mixedInput (W : ModuleRep.{v,u,w} P.realParabolicPair) :
    ModuleRep.{v,u,w} (Q.mixedPair P) :=
  (Q.mixedInflate P W).detTwist
    (Q.nilModule.restrictAlong (Q.mixedInclusion P) (Q.mixedInclusion_isGeometric P))
    (Q.mixedTangent_one P)

theorem mixedInput_adjoint {W : ModuleRep.{v,u,w} P.realParabolicPair}
    {V : ModuleRep.{v,u,w} Q.levi.group.harishChandraPair} {c : V.Space →ₗ[ℂ] W.Space}
    (h : ModuleRep.IsRightAdjointValue P.realParabolicPairInclusion W V c) :
    ModuleRep.IsRightAdjointValue (Q.mixedInclusion P) (Q.mixedInput P W) (Q.standardInput V) c :=
  (Q.mixedInflate_adjoint P h).detTwist Q.nilModule
    (fun _ X h => Q.intermediateTangent_one (a := X.val) h)
    (fun _ X h => Q.intermediateTangent_inv (a := X.val) h) (Q.mixedTangent_one P)

/-- Standard induction of a normalized real parabolic induction is a single
derived right adjoint on the normalized and determinant-twisted coefficient. -/
theorem standard_normalized_iff (σ : HilbertRepresentation.{v,max u v w} P.zeroLeviSubgroup)
    (ν : P.ComplexDual) (hσ : IsAdmissibleLC σ.action P.zeroLevi.maximalCompact)
    (X : ModuleRep.{v,u,z} R.harishChandraPair) :
    Q.IsStandardInduction (hilbertPairModule Q.levi.group (P.normalizedInduction σ ν)) X ↔
      IsDerivedRightAdjointValue (Q.mixedMap P) Q.degree
        (Q.mixedInput P (P.realParabolicCoefficient (hilbertPairModule P.zeroLevi σ) ν)) X := by
  obtain ⟨c,hc⟩ := ParabolicPair.realParabolicInductionAdjoint.{u,v,max u w} P σ ν hσ
  exact isStandardInduction_iff_mixed.{u,v,w,z} Q P (Q.mixedInput_adjoint P hc) X

end Langlands.RealReductive.VoganThetaParabolic

import Langlands.Ngo.Counting.KottwitzPicard
import Langlands.Ngo.Counting.UnramifiedPicardProof
import Langlands.GroupScheme.IntegralModel.TorusNeutralKernelProof
import Langlands.Geometry.Building.Kottwitz.TorusMapProof
import Langlands.Geometry.Building.Kottwitz.TorusMapDescentProof

/-! # Identifying the two unramified quotients -/

noncomputable section
namespace Langlands.Ngo.Counting

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme GaloisPointComparison
open scoped _root_.CategoryTheory.MonObj
open LocalGalois.Separable LocalGalois.Separable.UnramifiedCompletion
open ValuativeRel Geometry.Building Geometry.Building.Kottwitz BaseChange.Unitary

universe u

private lemma common_quotient {A P Q : Type*} [Group A] [Group P] [Group Q]
    (f : A →* P) (g : A →* Q) (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hk : ∀ a, f a = 1 ↔ g a = 1) : ∃ e : P ≃* Q, ∀ a, e (f a) = g a := by
  have h : f.ker = g.ker := Subgroup.ext hk
  let u := QuotientGroup.quotientKerEquivOfSurjective f hf
  let v := (QuotientGroup.quotientMulEquivOfEq h).trans
    (QuotientGroup.quotientKerEquivOfSurjective g hg)
  refine ⟨u.symm.trans v, fun a => ?_⟩
  change v (u.symm (u (QuotientGroup.mk a))) = g a
  rw [u.symm_apply_apply]
  rfl

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 180000

/-- The two surjections from the unramified points have the same kernel,
and their equivariance gives equivariance of the induced isomorphism. -/
theorem kottwitzPicard : KottwitzPicardStatement.{u} := by
  intro F _ _ _ _ U L i hi T D
  let : IsAffine T.X.left := D.isTorus.isMultiplicativeType.isAffine
  let : LocallyOfFiniteType T.X.hom := D.isTorus.isMultiplicativeType.locallyOfFiniteType
  let : Smooth D.neutral.group.X.hom := D.neutral_smooth
  let : ConnectedSpace (integralSpecialFibre F D.neutral.group).X.left := D.connected
  obtain ⟨hf, hk, ha⟩ := unramifiedPicard F i hi T D.neutral
  let : Algebra ↥𝒪[F] (fixedFieldIntegers F) := Valuation.HasExtension.instAlgebraInteger
    (vR := valuation F) (vA := fixedFieldValuation F)
  let : IsScalarTower ↥𝒪[F] (fixedFieldIntegers F) U := Valuation.HasExtension.instIsScalarTowerInteger
    (vR := valuation F) (vA := fixedFieldValuation F)
  have hker := IntegralModel.torusNeutralKernel F T D.isTorus
    (D.toRelativeComponentModelData.baseChange (fixedFieldIntegers F) U) D.points
  let f := unramifiedPicardClass D.neutral i
  let κ := torusKottwitz F F T D.isTorus
  have hκ : Function.Surjective κ := (torusKottwitzExistence F F T D.isTorus).2.2.1
  have heq (b) : f b = 1 ↔ κ b = 1 := by
    refine (hk b).trans ?_
    change D.neutral.baseChangeUnramified.integralPoints = _ at hker
    rw [hker, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]
    rfl
  obtain ⟨e, he⟩ := common_quotient f κ hf hκ heq
  refine ⟨e, ⟨he, ?_⟩, ?_⟩
  · intro δ τ hτ p
    obtain ⟨b, rfl⟩ := hf p
    have h := (congrArg e (ha δ hτ b).symm).trans (he _)
    exact (congrArg Multiplicative.toAdd h).trans
      (((torusKottwitzDescent F T D.isTorus).1 δ b).trans
        (congrArg (torusGammaRepresentation F U (SeparableClosure F) T δ)
          (congrArg Multiplicative.toAdd (he b).symm)))
  · intro e' he'
    apply MulEquiv.ext
    intro p
    obtain ⟨b, rfl⟩ := hf p
    exact (he'.1 b).trans (he b).symm

end Langlands.Ngo.Counting

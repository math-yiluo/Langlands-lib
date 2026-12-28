import Langlands.GroupScheme.Rational.QuasiSplitInnerFormModelUniqueStatement
import Langlands.GroupScheme.Adjoint.ExistenceProof
import Langlands.GroupScheme.BaseChangeReflection
import Langlands.GroupScheme.Reductive.PinnedInnerWeylCriterion
import Langlands.GroupScheme.Reductive.SemilocalQuasiSplitInnerFormProof
import Langlands.GroupScheme.Reductive.SplitIsogenyRigidityReduction
import Langlands.GroupScheme.RelativeInnerForm
import Langlands.GroupScheme.RelativeLevi.HenselianBorelReduction

/-! # Uniqueness of quasi-split inner models over fields -/

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme

variable {k : Type u} [Field k] {G H A : GroupScheme (Spec (CommRingCat.of k))}

/-- A field-defined geometric Borel supplies a relative Borel on the field spectrum. -/
theorem IsQuasiSplit.isRelativeQuasiSplit (h : IsQuasiSplit G) : IsRelativeQuasiSplit G := by
  obtain ⟨B, i, hi⟩ := h.exists_isGeometricBorelSubgroup
  exact ⟨h.isConnectedReductive.isReductive, B, i,
    hi.isRelativeBorelSubgroup h.isConnectedReductive⟩

/-- The finite Galois family has inner discrepancy on every refinement, also after
postcomposing the family by an isomorphism defined over the ground field. -/
theorem QuasiSplitInnerForm.isEtaleInnerForm_of_iso (q : QuasiSplitInnerForm H) (e : H ≅ G) :
    q.isAdjointQuotient.innerAction.IsEtaleInnerForm G := by
  let b := Spec.map (CommRingCat.ofHom (algebraMap k q.carrier))
  have hb : Etale b := by
    let : Algebra.FinitePresentation k q.carrier :=
      Algebra.FinitePresentation.of_finiteType.mp inferInstance
    rw [HasRingHomProperty.Spec_iff (P := @Etale)]
    exact RingHom.etale_algebraMap.mpr
      ⟨Algebra.FormallyEtale.of_isSeparable k q.carrier, inferInstance⟩
  refine ⟨Over.mk b, hb, (fieldExtension_fpqc k q.carrier).1,
    q.localIso.trans (LocalGroupIso.ofIso e _), ?_⟩
  intro T x y
  refine ⟨q.cocycle.toFun x y, ?_⟩
  intro W t g
  rw [← q.cocycle.naturality t x y]
  exact congrArg (fun z => z ≫ e.hom.hom.hom) (q.hasDiscrepancy (t ≫ x) (t ≫ y) g)

/-- Reverse the local family so that the inner action is that of the group being presented. -/
theorem QuasiSplitInnerForm.model_isEtaleInnerForm {π : G ⟶ A} (hπ : IsAdjointQuotient π)
    (q : QuasiSplitInnerForm H) (e : H ≅ G) :
    hπ.innerAction.IsEtaleInnerForm q.model :=
  AutomorphicAction.IsEtaleInnerForm.symm _ q.isAdjointQuotient.isFppfQuotient
    hπ.isFppfQuotient _ q.isAdjointQuotient.innerAction_restrict hπ.innerAction_restrict
    (q.isEtaleInnerForm_of_iso e)

/-- Apply uniqueness over a semilocal base to the two models as inner forms of `G`. -/
theorem quasiSplitInnerFormModelUnique : QuasiSplitInnerFormModelUniqueStatement.{u} := by
  intro k _ G G' hG he q q'
  obtain ⟨e⟩ := he
  obtain ⟨A, π, hπ⟩ := adjointQuotientExistence k G hG
  exact (reductiveSemilocalQuasiSplitInnerForm k inferInstance G hG.isReductive A π
    hπ.isFppfQuotient hπ.innerAction hπ.innerAction_restrict).2 q.model q'.model
    q.isQuasiSplit.isRelativeQuasiSplit (q.model_isEtaleInnerForm hπ (Iso.refl G))
    q'.isQuasiSplit.isRelativeQuasiSplit (q'.model_isEtaleInnerForm hπ e.symm)

end Langlands.GroupScheme

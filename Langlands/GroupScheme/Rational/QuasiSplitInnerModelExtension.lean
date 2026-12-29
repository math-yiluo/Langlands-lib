import Langlands.GroupScheme.Rational.QuasiSplitInnerFormModelUniqueProof
import Langlands.GroupScheme.Rational.QuasiSplitInnerFormBaseChange
import Langlands.GroupScheme.Rational.InnerFormTrivialityBaseChange
import Langlands.GroupScheme.Adjoint.CenterQuotientReduction
import Langlands.GroupScheme.AutomorphicAction.BaseChangeCompatibility

/-! # Comparison of quasi-split inner models across an arbitrary field extension -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
universe u

namespace Langlands.GroupScheme.QuasiSplitInnerForm

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  (q : QuasiSplitInnerForm G) (K : Type u) [Field K] [Algebra k K]

local notation "b" => algebraBaseMap k K
local notation "BC" => GroupScheme.baseChange b

/-- Pulling the Galois cover back to `K` gives an étale presentation, even when the
pullback is disconnected. -/
theorem etaleInnerForm_fieldExtension :
    (q.isAdjointQuotient.innerAction.baseChange b).IsEtaleInnerForm ((BC).obj G) := by
  let U : Over (Spec (CommRingCat.of k)) :=
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k q.carrier)))
  let V := (Over.pullback b).obj U
  let r := (Over.mapPullbackAdj b).counit.app U
  let : Surjective U.hom := (fieldExtension_fpqc k q.carrier).1
  let : Etale U.hom := by
    let : Algebra.FinitePresentation k q.carrier :=
      Algebra.FinitePresentation.of_finiteType.mp inferInstance
    change Etale (Spec.map (CommRingCat.ofHom (algebraMap k q.carrier)))
    rw [HasRingHomProperty.Spec_iff (P := @Etale)]
    exact RingHom.etale_algebraMap.mpr
      ⟨Algebra.FormallyEtale.of_isSeparable k q.carrier, inferInstance⟩
  refine ⟨V, inferInstanceAs (Etale (Limits.pullback.snd U.hom b)),
    inferInstanceAs (Surjective (Limits.pullback.snd U.hom b)),
    (q.localIso.refine r).baseChangeFamily b, ?_⟩
  intro T x y
  refine ⟨(q.cocycle.baseChange b V r).toFun x y, ?_⟩
  intro W t g
  rw [← (q.cocycle.baseChange b V r).naturality t x y]
  exact LocalGroupIso.HasDiscrepancy.baseChange q.hasDiscrepancy b V r (t ≫ x) (t ≫ y) g

/-- The quasi-split model over `K` is isomorphic to the extension of the original model. -/
theorem nonempty_iso_model_fieldExtension (hG : IsConnectedReductive G)
    (qK : QuasiSplitInnerForm ((BC).obj G)) : Nonempty ((BC).obj q.model ≅ qK.model) := by
  have hGK := connectedReductiveFieldExtensionStatement k K G hG
  obtain ⟨A, π, hπ⟩ := adjointQuotientExistence K _ hGK
  have ha : (q.isAdjointQuotient.innerAction.baseChange b).restrict ((BC).map q.quotient) =
      AutomorphicAction.conjugation (𝟙 ((BC).obj q.model)) := by
    rw [← AutomorphicAction.baseChange_restrict, q.isAdjointQuotient.innerAction_restrict,
      AutomorphicAction.baseChange_conjugation, CategoryTheory.Functor.map_id]
  have he := AutomorphicAction.IsEtaleInnerForm.symm _
    (q.isAdjointQuotient.isFppfQuotient.baseChange_center b) hπ.isFppfQuotient
    _ ha hπ.innerAction_restrict (q.etaleInnerForm_fieldExtension K)
  exact (reductiveSemilocalQuasiSplitInnerForm K inferInstance _ hGK.isReductive A π
    hπ.isFppfQuotient hπ.innerAction hπ.innerAction_restrict).2 _ _
    (q.isQuasiSplit.fieldExtension (K := K)).isRelativeQuasiSplit he
    qK.isQuasiSplit.isRelativeQuasiSplit (qK.model_isEtaleInnerForm hπ (Iso.refl _))

end Langlands.GroupScheme.QuasiSplitInnerForm

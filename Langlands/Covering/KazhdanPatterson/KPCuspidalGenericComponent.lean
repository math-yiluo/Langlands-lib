import Langlands.Covering.KazhdanPatterson.KPCuspidalGenericComponentStatement
import Langlands.Automorphic.AssociatedPresentationSpectrum
import Langlands.Automorphic.CuspidalAdmissible.Existence
import Langlands.Automorphic.CuspidalSlicePresentation
import Langlands.Automorphic.CuspidalUnitaryLocalGenericity
import Langlands.Global.Factors.CuspidalSplitCentreUnitaryProof
import Langlands.TraceFormula.SigmaDiscreteTwistedGlobalizationReduction

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Automorphic NumberField IsDedekindDomain

attribute [local instance] localRealizationRationalAddCommGroup
  localRealizationContinuousAddCommGroup localRealizationSmoothAddCommGroup
  localRealizationFormsAddCommGroup LocalRealization.localRealizationSpaceAddCommGroup

variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]

local instance kpGenericStable {n : ℕ} : AddCommGroup (StableAutomorphicFunctions K n) :=
  Submodule.addCommGroup _

local instance kpGenericSpace {n : ℕ} (S : OperatorRealization K n) : AddCommGroup S.Space :=
  Submodule.addCommGroup _

set_option maxHeartbeats 1300000 in
/-- Transport the generic component of an irreducible admissible presentation to the
absolute value completion, preserving occurrence in the local restriction. -/
theorem kpCuspidalGenericComponent : KPCuspidalGenericComponentStatement := by
  intro F _ _ _ r S hS v ev he he'
  obtain ⟨A, hI, hA⟩ := cuspidalIrreducibleAdmissibleFiniteSliceExistence F r S
  obtain ⟨P, hP⟩ := S.exists_presentation_of_finiteSlice A hI hA
  have hu := cuspidalSplitCentreUnitaryCentralCharacter F r S hS
  obtain ⟨ψ, hg⟩ := P.exists_generic_at_completion hu v (hP v).1 (hP v).2
  let L := P.localComponent v
  let a := Matrix.GeneralLinearGroup.map (n := Fin (r + 1)) ev.toRingHom
  let b := Matrix.GeneralLinearGroup.map (n := Fin (r + 1)) ev.symm.toRingHom
  let π := L.representation.comp b
  have hgen := TraceFormula.isGeneric_of_ringEquiv ev.symm he' he L.representation π
    (fun _ => rfl) ψ hg
  refine ⟨L.Space, _, _, π, _, ?_, hgen⟩
  have hba (x) : b (a x) = x := by ext i j; simp [a, b]
  have hcomp : π.comp a = L.representation := MonoidHom.ext fun x =>
    congrArg L.representation (hba x)
  change IsCuspidalRealizationLocalComponent S v (π.comp a)
  rw [hcomp]
  let i := S.realization.localSubspaceInclusion v L (P.localComponent_le_full v)
  refine ⟨⟨i, fun hi => ?_⟩, P.localComponent_isotypicPart_eq_top v⟩
  obtain ⟨x, hx⟩ := CuspidalWhittaker.exists_ne_zero_of_ne_bot L (P.localComponent_ne_bot v)
  apply hx
  apply S.realization.localSubspaceInclusion_injective v L (P.localComponent_le_full v)
  change i.toLinearMap x = i.toLinearMap 0
  rw [hi, LinearMap.zero_apply, LinearMap.zero_apply]

end Langlands.KazhdanPatterson

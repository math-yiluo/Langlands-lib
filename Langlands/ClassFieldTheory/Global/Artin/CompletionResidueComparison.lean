import Langlands.Global.CompletionResidueAdic
import Langlands.Global.FiniteCompletionIntegers

/-! # Reduction of global integers in a finite completion -/

noncomputable section

open IsLocalRing Langlands.Global
open scoped NumberField ValuativeRel

namespace Langlands.ClassFieldTheory.Global.Artin

attribute [local instance] FiniteCompletion.valuativeRel

variable {K : Type*} [Field K] [NumberField K] (p : FinitePlace K)

/-- The embedding of global integers into the canonical valuation ring at `p`. -/
def globalIntegerMap : (𝓞 K) →+* 𝒪[FiniteCompletion K p] :=
  (FiniteCompletion.canonicalIntegersEquiv p).symm.toRingHom.comp
    (algebraMap (𝓞 K) (p.adicCompletionIntegers K))

theorem globalIntegerMap_coe (x : 𝓞 K) :
    (globalIntegerMap p x : FiniteCompletion K p) =
      algebraMap K (FiniteCompletion K p) (x : K) := rfl

/-- The residue field at the global prime identified with that of the local field. -/
def completionResidueEquiv : (𝓞 K ⧸ p.asIdeal) ≃+* 𝓀[FiniteCompletion K p] :=
  (CompletionResidue.adicResidueEquiv K p).trans (FiniteCompletion.canonicalResidueEquiv p).symm

theorem completionResidueEquiv_mk (x : 𝓞 K) :
    completionResidueEquiv p (Ideal.Quotient.mk p.asIdeal x) =
      residue 𝒪[FiniteCompletion K p] (globalIntegerMap p x) := by
  apply (FiniteCompletion.canonicalResidueEquiv p).injective
  rw [completionResidueEquiv, RingEquiv.trans_apply, RingEquiv.apply_symm_apply,
    CompletionResidue.adicResidueEquiv_mk, FiniteCompletion.canonicalResidueEquiv_residue]
  rfl

end Langlands.ClassFieldTheory.Global.Artin

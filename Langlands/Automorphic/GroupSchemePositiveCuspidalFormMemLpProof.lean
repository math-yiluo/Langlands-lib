import Langlands.Automorphic.GroupSchemePositiveCuspidalFormMemLpStatement
import Langlands.Automorphic.GroupSchemeCuspidalConvolutionCompact
import Langlands.Automorphic.GroupSchemeInvariantFormsComparison
import Langlands.Global.AdelicLeviCuspFormMajorantProof
import Langlands.Global.AdelicNormOneCuspidalPairing

/-! # Square integrability of descending classical cuspidal forms -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Automorphic.GroupSchemeFunctions

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
  Langlands.GroupScheme

universe u

theorem groupSchemePositiveCuspidalFormMemLp :
    GroupSchemePositiveCuspidalFormMemLpStatement.{u} := by
  intro F _ _ G _ _ hPD hG d n hsmooth hcalc ρ hρ hn K hK T i hi _ I _ e hc f hf
  let := hG.isAffineHom
  obtain ⟨φ, hφ⟩ :=
    (mem_positiveCuspidalFormSubrepresentation F G K ρ hsmooth hcalc hPD hG hρ hK hn T i f).mp hf
  let ψ := evaluate F G φ.val.val
  have hAuto : IsAutomorphicFunctionOn F G hsmooth (adelicDifferentialCommutator_of_smooth F G hsmooth)
      (rationalSubgroup F G) K ρ ψ :=
    (isAutomorphicFunctionOn_evaluate_iff F G hsmooth _ ρ K φ.val).mpr
      ((mem_adelicAutomorphicSubrepresentation F G K ρ hsmooth hcalc hG hρ hK hn φ.val).mp
        φ.property.1)
  have hCusp := hasZeroProperParabolicConstantTerms_of_normalized hPD hG φ.val.val φ.property.2
  obtain ⟨S, hCover, hDecay⟩ :=
    exists_rationalRepresentatives_cuspForm_rapidDecay hG hsmooth K hK ρ hn hρ ψ hAuto hCusp
  obtain ⟨C, hC⟩ := hDecay 0
  have hBound : ∀ y ∈ S, ‖ψ y‖ ≤ C := by
    intro y hy
    simpa only [pow_zero, mul_one] using hC y hy
  let E := positiveQuotientMeasurableEquiv F G T i hi I e hc
  have hPull : ψ = f ∘ LeftCosetSpace.mk (positiveRationalSubgroup F G T i) :=
    congrArg (evaluate F G) hφ
  have hRestrict : normOneRationalRestriction ψ = f ∘ E := by
    funext q
    obtain ⟨x, rfl⟩ := LeftCosetSpace.mk_surjective (rationalNormOneSubgroup F G) q
    rw [normOneRationalRestriction_mk hAuto.1, hPull]
    rfl
  refine ⟨⟨max 0 C, le_max_left _ _, ?_⟩, ?_⟩
  · intro q
    obtain ⟨p, rfl⟩ := E.surjective q
    obtain ⟨x, rfl⟩ := LeftCosetSpace.mk_surjective (rationalNormOneSubgroup F G) p
    obtain ⟨r, hr⟩ := hCover x
    change ‖(f ∘ E) (LeftCosetSpace.mk (rationalNormOneSubgroup F G) x)‖ ≤ max 0 C
    rw [← hRestrict, normOneRationalRestriction_mk hAuto.1, ← hAuto.1 _ ⟨r, rfl⟩ x.val]
    exact (hBound _ hr).trans (le_max_right _ _)
  · have hMemLp := memLp_normOneRationalRestriction hG hCover hAuto.2.1.1 hAuto.1 hBound 2
    have hComp : normOneRationalRestriction ψ ∘ E.symm = f := by
      rw [hRestrict]
      funext q
      exact congrArg f (E.apply_symm_apply q)
    rw [← hComp]
    exact hMemLp.comp_measurePreserving (measurePreserving_positiveQuotient_symm F G T i hi I e hc)

end Langlands.Automorphic.GroupSchemeFunctions

import Langlands.Automorphic.GroupSchemeRestrictionCanonicalCuspidalL2
import Langlands.Global.AdelicNormOneClassicalCuspidalDensity
import Langlands.Global.AdelicPrincipalQuotientProduct

/-! # Canonical cuspidal classes from norm-one restrictions -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory NumberField

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints
  PositiveRealTorus RestrictionSplitCentre

variable (F : Type) [Field F] [NumberField F]
  (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (hG : IsConnectedReductive G)

local notation "A" => AdelicGroupPoints F G
local notation "Q₁" => NormOneRationalQuotient F G
local notation "dq₁" => normOneRationalQuotientHaarMeasure F G

/-- A square-integrable norm-one restriction of a continuous rational-invariant
cuspidal function is represented by a canonical cuspidal class. -/
def AdelicNormOneCanonicalCuspidalClassStatement : Prop :=
  ∀ (f : A → ℂ), Continuous f →
    IsLeftInvariantUnder F G (AdelicGroupPoints.rationalSubgroup F G) f →
    HasZeroProperParabolicConstantTerms f → MemLp (normOneRationalRestriction f) 2 dq₁ →
    ∃ w : Lp ℂ 2 (canonicalMeasure F G),
      w ∈ canonicalFullAEL2CuspidalSubmodule F G centralSplitTorusCharacter parabolicDynamic hG ∧
      normOneRationalRestriction f =ᵐ[dq₁] fun q => w (canonicalNormOneQuotientHomeomorph F G hG q)

theorem adelicNormOneCanonicalCuspidalClass :
    AdelicNormOneCanonicalCuspidalClassStatement F G hG := by
  intro f hf hInv hCusp hLp
  let T := canonicalTorus F G
  let i := canonicalComponent F G
  have hs : IsSplitComponent i := isSplitComponent_canonicalComponent F G
  let := canonical_finiteIndex F G hG
  let := normOneHaarRightInvariant F G hG.smooth hG.connectedSpace
  let hi := canonical_characterRestrict_injective F G centralSplitTorusCharacter hG
  let hc := hs.1.2
  obtain ⟨I, _, ⟨e⟩⟩ := hs.1.1.1
  let : Fintype I := Fintype.ofFinite I
  let E := positiveQuotientMeasurableEquiv F G T i hi I e hc
  let φ := positiveQuotientOfNormOneRestriction T i hi I e hc hf hInv
  have hφ : MemLp φ 2 (positiveRationalQuotientHaarMeasure F G T i) :=
    hLp.comp_measurePreserving (measurePreserving_positiveQuotient_symm F G T i hi I e hc)
  let v := hφ.toLp φ
  have hv := mem_fullAEL2CuspidalSubmodule_of_normOneRestriction T i hi I e hc
    parabolicDynamic hG hf hInv hCusp v hφ.coeFn_toLp
  let w := canonicalL2Equiv F G v
  refine ⟨w, (mem_canonicalFullAEL2CuspidalSubmodule_iff F G centralSplitTorusCharacter
    parabolicDynamic hG w).mpr ?_, ?_⟩
  · rw [show (canonicalL2Equiv F G).symm w = v from (canonicalL2Equiv F G).symm_apply_apply v]
    exact hv
  have hw : (v : PositiveRationalQuotient F G T i → ℂ) =ᵐ[
      positiveRationalQuotientHaarMeasure F G T i] fun q => w (positiveToCanonicalQuotient hs q) :=
    (canonicalL2Equiv F G).symm_apply_apply v ▸
      coeFn_quotientL2Equiv_symm F G (canonicalSubgroup_eq_imageSubgroup F G) w
  have hcomp := (measurePreserving_positiveQuotient F G T i hi I e hc).quasiMeasurePreserving.ae_eq_comp
    (hφ.coeFn_toLp.symm.trans hw)
  have hLeft : normOneRationalRestriction f =ᵐ[dq₁] fun q => φ (E q) := by
    refine ae_of_all _ fun q => ?_
    obtain ⟨x, rfl⟩ := LeftCosetSpace.mk_surjective (rationalNormOneSubgroup F G) q
    rw [normOneRationalRestriction_mk hInv]
    exact (positiveQuotientOfNormOneRestriction_mk T i hi I e hc hf hInv x).symm
  have hRight : (fun q => w (positiveToCanonicalQuotient hs (E q))) =ᵐ[dq₁]
      fun q => w (canonicalNormOneQuotientHomeomorph F G hG q) := by
    refine ae_of_all _ fun q => ?_
    obtain ⟨x, rfl⟩ := LeftCosetSpace.mk_surjective (rationalNormOneSubgroup F G) q
    apply congrArg (fun z => w z)
    rw [coe_canonicalNormOneQuotientHomeomorph, normOneToQuotient_mk]
    exact quotientMeasurableEquiv_mk F G (imageSubgroup_eq_canonicalSubgroup hs).symm x.val
  exact hLeft.trans (hcomp.trans hRight)

end Langlands.Global

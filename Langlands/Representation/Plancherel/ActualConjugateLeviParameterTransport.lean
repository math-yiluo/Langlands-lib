import Langlands.Representation.Plancherel.ActualConjugateLeviV3Statement

/-! # Transport of unramified parameters between two conjugates of a Levi -/

noncomputable section

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

universe u uV

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme

namespace Langlands.Plancherel.ActualConjugateLeviV3

open DynamicOppositeStandardIntertwining ActualConjugateLeviTwist ActualCommonLeviV3

attribute [local instance]
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningIsAffine
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningT2Space
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningIsTopologicalGroup
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningT2Space2
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningLocallyCompactSpace
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningNonarchimedeanGroup
  DynamicOppositeStandardIntertwining.centralizerClosedImmersion
  DynamicOppositeStandardIntertwining.centralizerAffine
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology2

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) (g₀ g : RationalPoint F G.X)

/-- The isomorphism of the parameter schemes of two conjugates `g₀χg₀⁻¹` and `gχg⁻¹`, through
the parameter scheme of `χ`. -/
def conjugateParameterIso :
    parameterScheme (χ ≫ (G.innerIso g₀).hom) ≅ parameterScheme (χ ≫ (G.innerIso g).hom) :=
  (parameterConjugationIso χ g₀).symm ≪≫ parameterConjugationIso χ g

omit [LocallyOfFiniteType G.X.hom] in
/-- Transport along `conjugateParameterIso` carries the conjugate parameter of `χ` for `g₀` to
the conjugate parameter for `g`. -/
theorem transport_conjugateParameter (y : unramifiedCharacters (normCharacters χ)) :
    rationalUnramifiedCharacterTransport (conjugateParameterIso χ g₀ g)
        (conjugateParameter χ g₀ y) =
      conjugateParameter χ g y := by
  change rationalUnramifiedCharacterRestrict (conjugateParameterIso χ g₀ g).inv
      (rationalUnramifiedCharacterRestrict (parameterConjugationIso χ g₀).inv y) =
    rationalUnramifiedCharacterRestrict (parameterConjugationIso χ g).inv y
  rw [← rationalUnramifiedCharacterRestrict_comp]
  congr 1
  simp only [conjugateParameterIso, Iso.trans_inv, Iso.symm_inv, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

omit [LocallyOfFiniteType G.X.hom] in
/-- The transported regular function takes at the conjugate parameter for `g` the value of the
original function at the conjugate parameter for `g₀`. -/
theorem regularTransport_conjugateParameter
    (Q : unramifiedRegularFunctions (normCharacters (χ ≫ (G.innerIso g₀).hom)))
    (y : unramifiedCharacters (normCharacters χ)) :
    (rationalUnramifiedRegularFunctionsEquiv (conjugateParameterIso χ g₀ g) Q).val
        (conjugateParameter χ g y) =
      Q.val (conjugateParameter χ g₀ y) := by
  rw [← transport_conjugateParameter χ g₀ g y]
  exact rationalUnramifiedRegularFunctionsEquiv_val_transport _ Q _

omit [LocallyOfFiniteType G.X.hom] in
/-- The unitary conjugate parameter is the conjugate parameter of the underlying unramified
character. -/
theorem unitaryParameter_unitaryConjugateParameter
    (y : unitaryUnramifiedCharacters (normCharacters χ)) :
    unitaryParameter (χ ≫ (G.innerIso g).hom) (unitaryConjugateParameter χ g y) =
      conjugateParameter χ g (unitaryParameter χ y) := by
  apply Subtype.ext
  apply ContinuousMonoidHom.ext
  intro x
  rfl

end Langlands.Plancherel.ActualConjugateLeviV3

import Langlands.Representation.Families.RenardFamilyFiniteTypeStatements
import Langlands.Representation.CuspidalSupport.FiniteTypeComponentCharacterizationProof
import Langlands.Representation.CuspidalSupport.UniformConstituentLevelCriterion
import Langlands.Representation.Families.RenardFamilyCenterAdmissibleReduction
import Langlands.Representation.Families.RenardFamilyComponentSets
import Langlands.Representation.Families.RenardFamilyGeneration
import Langlands.Representation.Aubert.General.RationalPointSecondCountable

/-! # Renard VI.10.7, Variant of the Proposition: finite type of `(G, B)`-modules

The theorem `familyFiniteTypeComponentCharacterization` proves
`FamilyFiniteTypeComponentCharacterizationStatement` with no premise. Both directions apply the
complex characterization `Langlands.CuspidalSupport.finiteTypeComponentCharacterization`
(Renard VI.10.7, Lemma and Proposition) to complex representations built from the
`(G, B)`-module.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Aubert.General.RationalPointFamily
open Langlands.GroupScheme Langlands.CuspidalSupport
open Langlands.Jacquet.CoefficientRestriction

namespace Langlands.Renard.AlgebraicFamily

universe uF uV uB

/-- **Renard VI.10.7, Variant of the Lemma and the Proposition.** A `(G(F), B)`-module with
carrier in `Type (max uF uV)` is finitely generated over `B[G(F)]` if and only if it is
`B ⊗_ℂ ℨ(G)`-admissible and only finitely many inertial classes support irreducible
subquotients of its underlying complex representation. -/
theorem familyFiniteTypeComponentCharacterization :
    FamilyFiniteTypeComponentCharacterizationStatement.{uF, uV, uB} := by
  intro F _ _ _ _ G _ _ T i ν _ _ family B _ _ _ _ _ V _ _ _ _ ρ hρ _ τ
  let _ : TopologicalSpace (rationalPoints G) := pointTopology
  have hτ : IsSmooth (complexRepresentation ρ) := (isSmooth_complexRepresentation ρ).2 hρ
  have hC := finiteTypeComponentCharacterization.{uF, uV} F G T i ν family
  constructor
  · intro hfin
    refine ⟨fun K hK => centerAdmissible_of_complexCenterAdmissible
      (fun A hA => ((hC A).mp hA).1) ρ hτ hfin K hK, ?_⟩
    obtain ⟨S, hspan, hWfin⟩ := exists_finite_complexSubrepresentation ρ hτ hfin
    exact ((hC _).mp hWfin).2.subset
      (bernsteinComponentSet_eq_of_coefficient_span i ν family ρ hρ S hspan).le
  · rintro ⟨hadm, hset⟩
    have : SecondCountableTopology (rationalPoints G) := rationalPoint_secondCountable F G
    obtain ⟨K, hK, hdet⟩ := SmoothRep.uniformConstituentLevelCriterion (rationalPoints G) τ
      (fun D hD _ => ((hC D).mp (SmoothRep.finite_asModule_of_irreducible D hD)).1)
      (fun D hD hadmD => (hC (SmoothRep.directSum D)).mpr ⟨hadmD, hset.subset
        (bernsteinComponentSet_directSum_subset i ν family τ D (fun n => (hD n).2))⟩)
    obtain ⟨n, s, -, hs⟩ := hadm K hK
    exact coefficientFamilyGeneration (rationalPoints G) B V ρ hρ K hK hdet ⟨n, s, hs⟩

end Langlands.Renard.AlgebraicFamily

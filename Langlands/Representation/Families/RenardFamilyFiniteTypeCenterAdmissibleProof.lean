import Langlands.Representation.Families.RenardFamilyFiniteTypeStatements
import Langlands.Representation.Families.RenardFamilyCenterAdmissibleReduction
import Langlands.Representation.CuspidalSupport.FiniteTypeCenterAdmissibleProof

/-! # Centre admissibility of finite-type families (Renard VI.10.7, Variant)

The theorem `familyFiniteTypeCenterAdmissible` proves
`FamilyFiniteTypeCenterAdmissibleStatement` with no premise. It applies the coefficient
reduction `centerAdmissible_of_complexCenterAdmissible` to the rational points of `G` and
closes its hypothesis, the complex Theorem of VI.10.7 for that group, with
`finiteTypeCenterAdmissible`.
-/

set_option autoImplicit false

open CategoryTheory
open scoped CategoryTheory.MonObj
open Langlands.Aubert.General Langlands.Aubert.General.RepresentedParabolic
open Langlands.GroupScheme
open Langlands.Jacquet.CoefficientRestriction

namespace Langlands.Renard.AlgebraicFamily

universe u v uB

/-- **Renard VI.10.7, Variant of the Theorem.** A smooth `(G, B)`-module of finite type over
`B[G(k)]` is `B ⊗_ℂ ℨ(G)`-admissible: for every compact open subgroup `K`, its `K`-fixed
vectors lie in the `B`-span of the centre translates of finitely many of them. The proof
applies the complex Theorem to a complex subrepresentation of finite type whose carrier spans
the family over `B`. -/
theorem familyFiniteTypeCenterAdmissible :
    FamilyFiniteTypeCenterAdmissibleStatement.{u, v, uB} := by
  intro k _ _ _ _ _ G hG
  have := hG.isAffineHom
  let : TopologicalSpace (rationalPoints G) := RationalPointFamily.pointTopology
  intro _ _ B _ _ _ _ _ V _ _ _ _ ρ hρ _
  dsimp only
  intro hfin K hK
  refine centerAdmissible_of_complexCenterAdmissible
    (G := rationalPoints G) (ρ := ρ) ?_ ((isSmooth_complexRepresentation ρ).2 hρ) hfin K hK
  exact finiteTypeCenterAdmissible.{u, v} k G hG

end Langlands.Renard.AlgebraicFamily

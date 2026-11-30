import Langlands.BruhatTits.SpecialCompact.JointBasisProof
import Langlands.Representation.Exponents.MaximalLeviBlockStatements
import Langlands.Representation.Exponents.MaximalLeviBlockAssembly
import Langlands.Representation.Exponents.MaximalLeviBlockFullness
import Langlands.Representation.Exponents.MaximalLeviBlockCuspidality
import Langlands.Representation.Exponents.MaximalLeviReducibilityFromJointBasisProof
import Langlands.Representation.Exponents.LeviInductionNoSupercuspidalSubquotientProof
import Langlands.Representation.Exponents.LeviSupercuspidalInductionAssociationProof

/-! # Renard VII.1.3, Corollary: the block of a non-self-associate supercuspidal

`maximalLeviBlockStatements_of_inputs` derives the corollary from the supercuspidal
subquotient exclusion of VI.5.2 and the association theorem of VI.5.4; the joint
special-compact basis gives the VII.1.3 reducibility criterion and the compact
restriction used to construct the projection onto the Levi block.
`maximalLeviBlockStatements` applies it to the theorems
`leviInductionNoSupercuspidalSubquotient` and `leviSupercuspidalInductionAssociation`.
-/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Aubert.General.RepresentedParabolic

open GroupScheme

/-- The maximal-Levi block consequences follow from the supercuspidal
subquotient exclusion of VI.5.2 and the association theorem of VI.5.4. -/
theorem maximalLeviBlockStatements_of_inputs
    (h52 : LeviInductionNoSupercuspidalSubquotientStatement.{u, max u v})
    (hassoc : LeviSupercuspidalInductionAssociationStatement.{u, max u v}) :
    MaximalLeviBlockStatements.{u, v} := by
  have hJoint := BruhatTits.SpecialCompact.jointSpecialCompactBasisExistence.{u}
  have hThm := maximalLeviReducibilityFromJointBasis.{u, max u v} hJoint
  intro k _ _ _ _ _ G hG
  have := hG.isAffineHom
  let : TopologicalSpace (rationalPoints G) := RationalPointFamily.pointTopology
  intro _ _ P M U p l r hp hl hr hmul hproper hmax
  have := hl.isConnectedReductive.isAffineHom
  let : TopologicalSpace (rationalPoints M) := leviPointTopology l hl
  have : LocallyCompactSpace (rationalPoints M) := leviPoints_locallyCompactSpace p l hp hl
  have : NonarchimedeanGroup (rationalPoints M) := leviPoints_nonarchimedeanGroup p l hp hl
  intro ρ hirr hcusp hw IsTwist InBlockM InBlockG
  -- parts (i) and (ii), from the Theorem
  obtain ⟨hI, hII⟩ := maximalLeviBlock_irreducible_detection hThm k G hG P M U p l r hp hl hr
    hmul hproper hmax ρ hirr hcusp hw
  -- (iii): induction maps the `M`-block into the `G`-block (VI.5.2, VI.5.4)
  have ha := leviInduction_subquotient_isSubquotient_twist h52 hassoc G hG P M U p l r hp hl hr
    hmul ρ hcusp
  have hInto : ∀ X : SmoothRep.{0, u, max u v} ℂ (rationalPoints M), InBlockM X →
      InBlockG ((leviInductionFunctor p l r hp hr hl hmul).obj X) := by
    intro X hX
    exact ha X hX
  -- every object of the `M`-block is supercuspidal (VI.5.2)
  have hsc := inTwistBlock_properJacquet_subsingleton.{u, v} h52 p l hp hl ρ hcusp
  -- (iii): fullness
  have hFull := leviInduction_full_of_inTwistBlock.{u, v} hG p l r hp hl hr hmul ρ hw hsc
  -- (iii): essential surjectivity, with the counit input
  have hcounit := leviCounit_blockInput.{u, v} hG p l r hp hl hr hmul ρ hw hsc
  have hEss := maximalLeviBlock_essSurj hThm h52 hassoc hJoint k G hG P M U p l r hp hl hr hmul
    hproper hmax ρ hirr hcusp hw
  have hEss' : ∀ Y : SmoothRep.{0, u, max u v} ℂ (rationalPoints G), InBlockG Y →
      ∃ X : SmoothRep.{0, u, max u v} ℂ (rationalPoints M), InBlockM X ∧
        Nonempty ((leviInductionFunctor p l r hp hr hl hmul).obj X ≅ Y) := by
    refine hEss ?_
    intro X hX ε hε
    obtain ⟨hs, hk⟩ := hcounit X hX ε hε
    refine ⟨hs, ?_⟩
    intro X' hX' g x
    exact hk X' hX' g x
  -- (iii): faithfulness
  have : (leviInductionFunctor p l r hp hr hl hmul).Faithful :=
    leviInductionFunctor_faithful p l r hp hr hl hmul
  exact ⟨hI, hII, hInto, hFull, inferInstance, hEss'⟩

/-- Renard VII.1.3, Corollary, parts (i)–(iii): induction from a maximal Levi preserves
irreducibility on the unramified twists of a non-self-associate irreducible
supercuspidal representation, the Jacquet functor detects the nonzero objects of the
block on `G(F)`, and induction is an equivalence between the two blocks. -/
theorem maximalLeviBlockStatements : MaximalLeviBlockStatements.{u, v} :=
  maximalLeviBlockStatements_of_inputs.{u, v}
    leviInductionNoSupercuspidalSubquotient.{u, max u v}
    leviSupercuspidalInductionAssociation.{u, max u v}

end Langlands.Aubert.General.RepresentedParabolic

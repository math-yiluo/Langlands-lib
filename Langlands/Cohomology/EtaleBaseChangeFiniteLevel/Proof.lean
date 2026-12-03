import Langlands.Cohomology.EtaleBaseChangeFiniteLevel.ReductionProof
import Langlands.Cohomology.EtaleBaseChangeFiniteLevel.SectionsProof
import Langlands.Cohomology.EtaleBaseChangeFiniteLevel.InjectiveAcyclicProof

/-!
# Finite-level descent of étale cohomology classes

The reduction to descent of sections and acyclicity of pulled-back injectives
works at the derived-category universes of the finite-level statement.
-/

namespace Langlands.Cohomology.EtaleBaseChangeFiniteLevel

open CategoryTheory _root_.AlgebraicGeometry
open Langlands.Geometry.EtaleDerivedSections

universe u wL wR

variable {K L : Type u} [Field K] [Field L] [Algebra K L]
  {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of K)) (R : Type u) [CommRing R]

/-- Every étale cohomology class after separable algebraic base change descends
to a finite intermediate field via the canonical pullback with coefficients. -/
theorem baseChangeCohomologyFiniteLevel [Algebra.IsSeparable K L]
    [QuasiCompact f] [QuasiSeparated f]
    [HasDerivedCategory.{wL} (ModuleSheaf (geometricScheme (L := L) f) R)]
    [HasDerivedCategory.{wR} (ModuleCat.{u} R)] :
    BaseChangeCohomologyFiniteLevelStatement (L := L) f R :=
  baseChangeCohomologyFiniteLevelReduction f R
    (baseChangeSectionsFiniteLevel (L := L) f R)
    (baseChangeInjectiveAcyclic (L := L) f R)

end Langlands.Cohomology.EtaleBaseChangeFiniteLevel

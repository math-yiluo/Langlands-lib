import Langlands.Automorphic.GroupSchemeCanonicalFixedProfileCuspidalFinitenessStatement
import Langlands.Global.AdelicL2FiniteVectorDensity
import Langlands.Global.AdelicIwasawaStatement
import Langlands.Representation.Unitary.DiscretePart

/-! # Joint admissibility of irreducible cuspidal subspaces of the canonical quotient -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global

open Langlands.Automorphic.GroupSchemeFunctions Langlands.GroupScheme
  AdelicGroupPoints InfiniteAdelicGroupPoints RestrictionSplitCentre

/-- In an irreducible closed invariant subspace of the cuspidal part of `L²([G])`, the
tuples of vectors fixed by an open subgroup of `G(𝔸_f)` on which the archimedean maximal
compact subgroup acts through a given matrix representation form a finite-dimensional
space. -/
def AdelicL2CuspidalJointAdmissibilityStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left] [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom]
    (hPD : ParabolicDynamicStatement.{0}) (hG : IsConnectedReductive G)
    (K : Subgroup (AdelicGroupPoints F G)), IsMaximalCompactSubgroup F G K →
    ∀ {N d : ℕ} (rho : MatrixRepresentation G (Fin N)), 0 < N → IsClosedSubgroup rho →
    SmoothOfRelativeDimension d G.X.hom →
    let R := canonicalL2BoundedRightAction hG
    let Kinf := K.comap (ofInfinite F G).toMonoidHom
    ∀ (V : Submodule ℂ (Lp ℂ 2 (canonicalMeasure F G))),
      Langlands.Analysis.IsIrreducibleSubrepresentation
        (canonicalL2RightAction F G centralSplitTorusCharacter hG) V →
      V ≤ canonicalFullAEL2CuspidalSubmodule F G centralSplitTorusCharacter hPD hG →
    ∀ (L : Subgroup (FiniteAdelicGroupPoints F G)),
      IsOpen (L : Set (FiniteAdelicGroupPoints F G)) →
    ∀ (m : ℕ) (τ : Kinf →* Matrix (Fin m) (Fin m) ℂ),
      ∃ A : Submodule ℂ (Fin m → Lp ℂ 2 (canonicalMeasure F G)), FiniteDimensional ℂ A ∧
        ∀ x : Fin m → Lp ℂ 2 (canonicalMeasure F G), x ∈ A ↔
          (∀ i, x i ∈ V) ∧
          (∀ l ∈ L, ∀ i, R (ofFinite F G l) (x i) = x i) ∧
          ∀ (k : Kinf) (i : Fin m), R (ofInfinite F G k.val) (x i) = ∑ j, τ k j i • x j

end Langlands.Global

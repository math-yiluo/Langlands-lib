import Langlands.Automorphic.GroupSchemeCanonicalFixedProfileCuspidalFinitenessStatement
import Langlands.Global.AdelicL2FiniteSumStatement
import Langlands.Global.AdelicL2FiniteVectorDensity
import Langlands.Global.AdelicIwasawaStatement
import Langlands.Representation.Archimedean.SmoothVectors
import Langlands.Representation.Unitary.DiscretePart

/-! # Algebraic irreducibility of the finite vectors of an irreducible cuspidal subspace -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj ContDiff Manifold

set_option autoImplicit false

namespace Langlands.Global

open Langlands.Archimedean Langlands.Automorphic.GroupSchemeFunctions Langlands.GroupScheme
  AdelicGroupPoints InfiniteAdelicGroupPoints RestrictionSplitCentre

/-- In an irreducible closed invariant subspace `V` of the cuspidal part of `L²([G])`, the
finite vectors of `V` form an irreducible `(𝔤, K_∞) × G(𝔸_f)`-module: a subspace of them
stable under the archimedean maximal compact subgroup, under `G(𝔸_f)` and under the real Lie
derivatives is zero or consists of all finite vectors of `V`. -/
def AdelicL2CuspidalAlgebraicIrreducibilityStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left] [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom]
    (hPD : ParabolicDynamicStatement.{0}) (hG : IsConnectedReductive G)
    (K : Subgroup (AdelicGroupPoints F G)), IsMaximalCompactSubgroup F G K →
    ∀ {N d : ℕ} (rho : MatrixRepresentation G (Fin N)), 0 < N → IsClosedSubgroup rho →
    ∀ (hsmooth : SmoothOfRelativeDimension d G.X.hom),
    letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F G hsmooth
    let R := canonicalL2BoundedRightAction hG
    let π := R.comp (ofInfinite F G).toMonoidHom
    let Kinf := K.comap (ofInfinite F G).toMonoidHom
    let I := 𝓘(ℝ, smoothModel F d)
    ∀ (V : Submodule ℂ (Lp ℂ 2 (canonicalMeasure F G))),
      Langlands.Analysis.IsIrreducibleSubrepresentation
        (canonicalL2RightAction F G centralSplitTorusCharacter hG) V →
      V ≤ canonicalFullAEL2CuspidalSubmodule F G centralSplitTorusCharacter hPD hG →
    ∀ (M : Submodule ℂ (Lp ℂ 2 (canonicalMeasure F G))),
      M ≤ V ⊓ canonicalL2FiniteSubmodule hG K →
      (∀ k : Kinf, ∀ x ∈ M, R (ofInfinite F G k.val) x ∈ M) →
      (∀ l : FiniteAdelicGroupPoints F G, ∀ x ∈ M, R (ofFinite F G l) x ∈ M) →
      (∀ (X : smoothModel F d), ∀ x ∈ M, lieDerivative I π X x ∈ M) →
      M = ⊥ ∨ M = V ⊓ canonicalL2FiniteSubmodule hG K

end Langlands.Global

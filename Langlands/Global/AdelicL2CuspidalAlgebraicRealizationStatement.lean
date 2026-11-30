import Langlands.Automorphic.GroupSchemeCanonicalFixedProfileCuspidalFinitenessStatement
import Langlands.Global.AdelicL2FiniteSumStatement
import Langlands.Global.AdelicL2FiniteVectorDensity
import Langlands.Global.AdelicIwasawaStatement
import Langlands.Representation.Archimedean.SmoothVectors
import Langlands.Representation.Unitary.DiscretePart

/-! # Irreducible algebraic cuspidal submodules are finite vectors of their closures -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj ContDiff Manifold

set_option autoImplicit false

namespace Langlands.Global

open Langlands.Archimedean Langlands.Automorphic.GroupSchemeFunctions Langlands.GroupScheme
  AdelicGroupPoints InfiniteAdelicGroupPoints RestrictionSplitCentre

/-- Let `M` be a nonzero subspace of the smooth finite vectors of the cuspidal part `S` of
`L²([G])` that is stable under the archimedean maximal compact subgroup `K_∞`, under `G(𝔸_f)`
and under the real Lie derivatives, and that has no stable subspaces other than `0` and `M`.
Then the closure of `M` is an irreducible closed invariant subspace of `L²([G])`, and its
finite vectors are exactly `M`. -/
def AdelicL2CuspidalAlgebraicRealizationStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left] [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom]
    (hPD : ParabolicDynamicStatement.{0}) (hG : IsConnectedReductive G)
    (K : Subgroup (AdelicGroupPoints F G)), IsMaximalCompactSubgroup F G K →
    ∀ {N d : ℕ} (rho : MatrixRepresentation G (Fin N)), 0 < N → IsClosedSubgroup rho →
    ∀ (hsmooth : SmoothOfRelativeDimension d G.X.hom),
    letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F G hsmooth
    let E := Lp ℂ 2 (canonicalMeasure F G)
    let R := canonicalL2BoundedRightAction hG
    let π := R.comp (ofInfinite F G).toMonoidHom
    let Kinf := K.comap (ofInfinite F G).toMonoidHom
    let I := 𝓘(ℝ, smoothModel F d)
    let S := canonicalFullAEL2CuspidalSubmodule F G centralSplitTorusCharacter hPD hG
    let Fn := canonicalL2FiniteSubmodule hG K
    let IsStable : Submodule ℂ E → Prop := fun M' =>
      (∀ k : Kinf, ∀ x ∈ M', R (ofInfinite F G k.val) x ∈ M') ∧
      (∀ l : FiniteAdelicGroupPoints F G, ∀ x ∈ M', R (ofFinite F G l) x ∈ M') ∧
      ∀ X : smoothModel F d, ∀ x ∈ M', lieDerivative I π X x ∈ M'
    ∀ (M : Submodule ℂ E), M ≤ S ⊓ Fn ⊓ Langlands.Archimedean.smoothVectors I π →
      IsStable M → M ≠ ⊥ →
      (∀ M' : Submodule ℂ E, M' ≤ M → IsStable M' → M' = ⊥ ∨ M' = M) →
      Langlands.Analysis.IsIrreducibleSubrepresentation
          (canonicalL2RightAction F G centralSplitTorusCharacter hG) M.topologicalClosure ∧
        M.topologicalClosure ⊓ Fn = M

end Langlands.Global

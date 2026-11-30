import Langlands.Automorphic.GroupSchemeCanonicalFixedProfileCuspidalFinitenessStatement
import Langlands.Global.AdelicL2FiniteSumStatement
import Langlands.Global.AdelicL2FiniteVectorDensity
import Langlands.Global.AdelicIwasawaStatement
import Langlands.Representation.Archimedean.SmoothVectors
import Langlands.Representation.Unitary.DiscretePart

/-! # Algebraic isotypic components of the cuspidal finite vectors -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj ContDiff Manifold

set_option autoImplicit false

namespace Langlands.Global

open Langlands.Archimedean Langlands.Automorphic.GroupSchemeFunctions Langlands.GroupScheme
  AdelicGroupPoints InfiniteAdelicGroupPoints RestrictionSplitCentre

/-- Let `V` be an irreducible closed invariant subspace of the cuspidal part `S` of `L²([G])`.
The sum of all subspaces `M` of the smooth finite vectors of `S` that are stable under the
archimedean maximal compact subgroup, under `G(𝔸_f)` and under the real Lie derivatives, and
are isomorphic to the finite vectors of `V` as `(𝔤, K_∞) × G(𝔸_f)`-modules, equals the space
of finite vectors in the sum of all irreducible closed invariant subspaces of `S` that are
unitarily equivalent to `V`. The isomorphism `T` of an `M` with the finite vectors of `V` is a
linear equivalence commuting with `K_∞`, with `G(𝔸_f)` and with the real Lie derivatives. -/
def AdelicL2CuspidalAlgebraicIsotypicStatement : Prop :=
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
    ∀ (V : Submodule ℂ E),
      Langlands.Analysis.IsIrreducibleSubrepresentation
        (canonicalL2RightAction F G centralSplitTorusCharacter hG) V →
      V ≤ S →
      sSup {M : Submodule ℂ E | M ≤ S ⊓ Fn ⊓ Langlands.Archimedean.smoothVectors I π ∧
          (∀ k : Kinf, ∀ x ∈ M, R (ofInfinite F G k.val) x ∈ M) ∧
          (∀ l : FiniteAdelicGroupPoints F G, ∀ x ∈ M, R (ofFinite F G l) x ∈ M) ∧
          (∀ X : smoothModel F d, ∀ x ∈ M, lieDerivative I π X x ∈ M) ∧
          ∃ T : M ≃ₗ[ℂ] ↥(V ⊓ Fn),
            (∀ (k : Kinf) (x x' : M),
              (x' : E) = R (ofInfinite F G k.val) x → (T x' : E) = R (ofInfinite F G k.val) (T x)) ∧
            (∀ (l : FiniteAdelicGroupPoints F G) (x x' : M),
              (x' : E) = R (ofFinite F G l) x → (T x' : E) = R (ofFinite F G l) (T x)) ∧
            (∀ (X : smoothModel F d) (x x' : M),
              (x' : E) = lieDerivative I π X x → (T x' : E) = lieDerivative I π X (T x))} =
        sSup {Q : Submodule ℂ E |
          Langlands.Analysis.IsIrreducibleSubrepresentation
            (canonicalL2RightAction F G centralSplitTorusCharacter hG) Q ∧ Q ≤ S ∧
          ∃ U : Q ≃ₗᵢ[ℂ] V, ∀ (a : AdelicGroupPoints F G) (x x' : Q),
            (x' : E) = R a x → (U x' : E) = R a (U x)} ⊓ Fn

end Langlands.Global

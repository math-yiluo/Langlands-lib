import Langlands.Automorphic.GroupSchemeCanonicalFixedProfileCuspidalFinitenessStatement
import Langlands.Global.AdelicL2FiniteSumStatement
import Langlands.Global.AdelicL2FiniteVectorDensity
import Langlands.Global.AdelicIwasawaStatement
import Langlands.Representation.Archimedean.SmoothVectors
import Langlands.Representation.Unitary.DiscretePart

/-! # Unitary equivalence of irreducible cuspidal subspaces with isomorphic finite vectors -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj ContDiff Manifold

set_option autoImplicit false

namespace Langlands.Global

open Langlands.Archimedean Langlands.Automorphic.GroupSchemeFunctions Langlands.GroupScheme
  AdelicGroupPoints InfiniteAdelicGroupPoints RestrictionSplitCentre

/-- Two irreducible closed invariant subspaces `V₁`, `V₂` of the cuspidal part of `L²([G])`
whose spaces of finite vectors are isomorphic as `(𝔤, K_∞) × G(𝔸_f)`-modules are unitarily
equivalent representations of `G(𝔸_F)`. The isomorphism `T` of finite vectors is a linear
equivalence that commutes with the archimedean maximal compact subgroup, with `G(𝔸_f)` and with
the real Lie derivatives; the conclusion is a linear isometric equivalence `V₁ ≃ V₂` that
commutes with every right translation. -/
def AdelicL2CuspidalEquivalenceReflectionStatement : Prop :=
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
    ∀ (V₁ V₂ : Submodule ℂ E),
      Langlands.Analysis.IsIrreducibleSubrepresentation
        (canonicalL2RightAction F G centralSplitTorusCharacter hG) V₁ →
      Langlands.Analysis.IsIrreducibleSubrepresentation
        (canonicalL2RightAction F G centralSplitTorusCharacter hG) V₂ →
      V₁ ≤ canonicalFullAEL2CuspidalSubmodule F G centralSplitTorusCharacter hPD hG →
      V₂ ≤ canonicalFullAEL2CuspidalSubmodule F G centralSplitTorusCharacter hPD hG →
    ∀ (T : ↥(V₁ ⊓ canonicalL2FiniteSubmodule hG K) ≃ₗ[ℂ]
        ↥(V₂ ⊓ canonicalL2FiniteSubmodule hG K)),
      (∀ (k : Kinf) (x x' : ↥(V₁ ⊓ canonicalL2FiniteSubmodule hG K)),
        (x' : E) = R (ofInfinite F G k.val) x → (T x' : E) = R (ofInfinite F G k.val) (T x)) →
      (∀ (l : FiniteAdelicGroupPoints F G) (x x' : ↥(V₁ ⊓ canonicalL2FiniteSubmodule hG K)),
        (x' : E) = R (ofFinite F G l) x → (T x' : E) = R (ofFinite F G l) (T x)) →
      (∀ (X : smoothModel F d) (x x' : ↥(V₁ ⊓ canonicalL2FiniteSubmodule hG K)),
        (x' : E) = lieDerivative I π X x → (T x' : E) = lieDerivative I π X (T x)) →
      ∃ U : V₁ ≃ₗᵢ[ℂ] V₂, ∀ (a : AdelicGroupPoints F G) (x x' : V₁),
        (x' : E) = R a x → (U x' : E) = R a (U x)

end Langlands.Global

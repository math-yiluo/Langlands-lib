import Langlands.Global.AdelicIwasawaStatement
import Langlands.Global.AdelicL2FiniteVectorDensity
import Langlands.Representation.Archimedean.SmoothVectors
import Langlands.Representation.Unitary.DiscretePart

/-! # Bounded infinitesimal intertwiners on the canonical quotient -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj ContDiff Manifold

set_option autoImplicit false

namespace Langlands.Global

open Langlands.Analysis (IsIrreducibleSubrepresentation)
open Langlands.Archimedean Langlands.GroupScheme
  AdelicGroupPoints InfiniteAdelicGroupPoints RestrictionSplitCentre

/-- A bounded map between irreducible quotient subspaces satisfying the weak Lie
intertwining relation on finite vectors commutes with the archimedean one-parameter
subgroups. -/
def AdelicL2BoundedInfinitesimalIntertwiningStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (hG : IsConnectedReductive G) (d : ℕ) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (K : Subgroup (AdelicGroupPoints F G)), IsMaximalCompactSubgroup F G K →
    letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F G hsmooth
    let E := Lp ℂ 2 (canonicalMeasure F G)
    let R := canonicalL2RightAction F G centralSplitTorusCharacter hG
    let π := (canonicalL2BoundedRightAction hG).comp (ofInfinite F G).toMonoidHom
    let A := smoothModel F d
    let I := 𝓘(ℝ, A)
    ∀ (V W : Submodule ℂ E), IsIrreducibleSubrepresentation R V →
      IsIrreducibleSubrepresentation R W →
      ∀ (T : E →L[ℂ] E), (∀ x ∈ V, T x ∈ W) →
      (∀ (X : A) (x : E), x ∈ V → IsCanonicalL2FiniteVector hG K x →
        ∀ (y : E), y ∈ W → IsCanonicalL2FiniteVector hG K y →
          Inner.inner ℂ (T (lieDerivative I π X x)) y +
            Inner.inner ℂ (T x) (lieDerivative I π X y) = 0) →
      ∀ (curve : ℝ → InfiniteAdelicGroupPoints F G),
        ContMDiff 𝓘(ℝ, ℝ) I ∞ curve →
        (∀ s t, curve (s + t) = curve s * curve t) →
        ∀ (t : ℝ) (x : E), x ∈ V → T (π (curve t) x) = π (curve t) (T x)

end Langlands.Global

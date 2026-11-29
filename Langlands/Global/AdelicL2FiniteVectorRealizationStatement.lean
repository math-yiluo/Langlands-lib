import Langlands.Global.AdelicL2FiniteSumStatement
import Langlands.Automorphic.GroupSchemeActualDifferential
import Langlands.Automorphic.GroupSchemeInvariantForms
import Langlands.Global.AdelicIwasawaStatement
import Langlands.Representation.Archimedean.SmoothVectorEnvelopingAction
import Langlands.Representation.Unitary.DiscretePart

/-! # The automorphic realization of finite vectors in an irreducible quotient subspace -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj ContDiff Manifold

set_option autoImplicit false
set_option maxRecDepth 4096

namespace Langlands.Global

open Langlands.Archimedean Langlands.Automorphic.GroupSchemeFunctions Langlands.GroupScheme
  AdelicGroupPoints InfiniteAdelicGroupPoints RestrictionSplitCentre

/-- The continuous representative map on the finite vectors of a closed irreducible
subspace is injective, linear, and compatible with the three finite-vector actions. -/
def AdelicL2FiniteVectorRealizationStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left] [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
    (K : Subgroup (AdelicGroupPoints F G)), IsMaximalCompactSubgroup F G K →
    ∀ {N d : ℕ} (rho : MatrixRepresentation G (Fin N)), IsClosedSubgroup rho →
    ∀ (hsmooth : SmoothOfRelativeDimension d G.X.hom),
    letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F G hsmooth
    letI := smoothLieGroup F G hsmooth
    let I := 𝓘(ℝ, smoothModel F d)
    letI : LieGroup I (minSmoothness ℝ 3) (InfiniteAdelicGroupPoints F G) :=
      LieGroup.of_le (n := ∞) (by simp)
    let R := canonicalL2BoundedRightAction hG
    let σ := R.comp (ofInfinite F G).toMonoidHom
    let Kinf := K.comap (ofInfinite F G).toMonoidHom
    let hcalc := adelicDifferentialCommutator_of_smooth F G hsmooth
    let dq := canonicalMeasure F G
    ∀ (V : Submodule ℂ (Lp ℂ 2 dq)),
      Langlands.Analysis.IsIrreducibleSubrepresentation
        (canonicalL2RightAction F G centralSplitTorusCharacter hG) V →
      let W := V ⊓ canonicalL2FiniteSubmodule hG K
      ∃ j : W →ₗ[ℂ] FinitePlotSmoothRationalFunctions F G, Function.Injective j ∧
        (∀ w : W,
          let φ := evaluate F G (j w).val
          IsAutomorphicFunctionOn F G hsmooth hcalc (rationalSubgroup F G) Kinf rho φ ∧
            IsLeftInvariantUnder F G (canonicalRationalSubgroup F G) φ ∧
            ((w.val : Lp ℂ 2 dq) : CanonicalQuotient F G → ℂ) =ᵐ[dq] fun q => φ q.out) ∧
        (∀ (k : Kinf) (w : W), ∃ y : W,
          y.val = R (ofInfinite F G k.val) w.val ∧
            j y = finitePlotSmoothRightAction F G (ofInfinite F G k.val) (j w)) ∧
        (∀ (b : FiniteAdelicGroupPoints F G) (w : W), ∃ y : W,
          y.val = R (ofFinite F G b) w.val ∧
            j y = finitePlotSmoothRightAction F G (ofFinite F G b) (j w)) ∧
        (∀ (D : AdelicEnvelopingAlgebra F G hsmooth) (w : W),
          ∃ w' : Langlands.Archimedean.smoothVectors I σ, w'.val = w.val ∧
            ∃ y : W, y.val = (SmoothVectorEnveloping.envelopingAction σ hcalc D w').val ∧
              j y = actualAdelicEnvelopingAction F G hsmooth D (j w))

end Langlands.Global

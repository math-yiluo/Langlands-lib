import Langlands.Automorphic.GroupSchemeCanonicalClassicalCuspidalDensityStatement
import Langlands.Global.AdelicL2CuspidalAlgebraicRealizationStatement
import Langlands.Representation.Unitary.UnitaryIsotypicHilbertSumStatement

/-! # Classical and unitary cuspidal isomorphism classes -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj ContDiff Manifold

set_option autoImplicit false
set_option maxRecDepth 4096

namespace Langlands.Global.RestrictionSplitCentre

open Langlands.Analysis Langlands.Archimedean Langlands.Automorphic.GroupSchemeFunctions
  Langlands.GroupScheme AdelicGroupPoints InfiniteAdelicGroupPoints

/-- Taking finite vectors and taking the Hilbert closure are inverse on the
irreducible occurrences in the canonical cuspidal space. Taking finite vectors
identifies unitary equivalence with algebraic isomorphism and hence induces the
bijection on classes of Getz–Hahn, Theorem 9.7.3. -/
def GroupSchemeCanonicalClassicalCuspidalClassBijectionStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left] [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom]
    (hPD : ParabolicDynamicStatement.{0}) (hG : IsConnectedReductive G)
    (K : Subgroup (AdelicGroupPoints F G)) (hK : IsMaximalCompactSubgroup F G K)
    {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hN : 0 < N) (hrho : IsClosedSubgroup rho)
    (hsmooth : SmoothOfRelativeDimension d G.X.hom),
    letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F G hsmooth
    let E := Lp ℂ 2 (canonicalMeasure F G)
    let R := canonicalL2BoundedRightAction hG
    let Kinf := K.comap (ofInfinite F G).toMonoidHom
    let π := R.comp (ofInfinite F G).toMonoidHom
    let I := 𝓘(ℝ, smoothModel F d)
    let S := canonicalFullAEL2CuspidalSubmodule F G centralSplitTorusCharacter hPD hG
    let Fn := canonicalL2FiniteSubmodule hG K
    let hcalc := adelicDifferentialCommutator_of_smooth F G hsmooth
    let C := (canonicalCuspidalFormL2Image F G centralSplitTorusCharacter Kinf rho hsmooth hcalc
      hPD hG hrho hK.isMaximalCompact_comap_ofInfinite hN).toSubmodule
    let IsStable : Submodule ℂ E → Prop := fun M =>
      (∀ k : Kinf, ∀ x ∈ M, R (ofInfinite F G k.val) x ∈ M) ∧
      (∀ l : FiniteAdelicGroupPoints F G, ∀ x ∈ M, R (ofFinite F G l) x ∈ M) ∧
      ∀ X : smoothModel F d, ∀ x ∈ M, lieDerivative I π X x ∈ M
    let IsAlgebraicOccurrence : Submodule ℂ E → Prop := fun M =>
      M ≤ C ∧ IsStable M ∧ M ≠ ⊥ ∧
        ∀ M' : Submodule ℂ E, M' ≤ M → IsStable M' → M' = ⊥ ∨ M' = M
    let IsHilbertOccurrence : Submodule ℂ E → Prop := fun V =>
      IsIrreducibleSubrepresentation (canonicalL2RightAction F G centralSplitTorusCharacter hG) V ∧
        V ≤ S
    let AlgebraicallyIsomorphic : (A B : Submodule ℂ E) → Prop := fun A B =>
      ∃ T : A ≃ₗ[ℂ] B,
        (∀ (k : Kinf) (x x' : A), (x' : E) = R (ofInfinite F G k.val) x →
          (T x' : E) = R (ofInfinite F G k.val) (T x)) ∧
        (∀ (l : FiniteAdelicGroupPoints F G) (x x' : A), (x' : E) = R (ofFinite F G l) x →
          (T x' : E) = R (ofFinite F G l) (T x)) ∧
        ∀ (X : smoothModel F d) (x x' : A), (x' : E) = lieDerivative I π X x →
          (T x' : E) = lieDerivative I π X (T x)
    (∀ f : C(CanonicalQuotient F G, ℂ), f ∈
        quotientCuspidalFormSubrepresentation F G (canonicalRestrictionTorus F G)
          (canonicalRestrictionComponent F G) Kinf rho hsmooth hcalc
          hPD hG hrho hK.isMaximalCompact_comap_ofInfinite hN →
        (∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖f x‖ ≤ B) ∧ MemLp f 2 (canonicalMeasure F G)) ∧
    C ≤ S ⊓ Fn ⊓ Langlands.Archimedean.smoothVectors I π ∧ IsStable C ∧
    (∀ V, IsHilbertOccurrence V → IsAlgebraicOccurrence (V ⊓ Fn) ∧
      (V ⊓ Fn).topologicalClosure = V) ∧
    (∀ M, IsAlgebraicOccurrence M → IsHilbertOccurrence M.topologicalClosure ∧
      M.topologicalClosure ⊓ Fn = M) ∧
    ∀ V W, (hV : IsHilbertOccurrence V) → IsHilbertOccurrence W →
      (UnitarilyEquivalentSubspaces R V W hV.1.2.2.1 ↔
        AlgebraicallyIsomorphic (V ⊓ Fn) (W ⊓ Fn))

end Langlands.Global.RestrictionSplitCentre

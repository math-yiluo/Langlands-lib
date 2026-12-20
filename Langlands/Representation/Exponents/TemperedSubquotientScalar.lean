import Langlands.Representation.Exponents.ArbitraryParabolicTempered

/-! # Scalar actions in subquotients of a tempered Jacquet module -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Aubert.General.RepresentedParabolic

open GroupScheme

universe u v w

/-- A nonzero subquotient of a normalized Jacquet module of a tempered representation
shares a split-component exponent with the Jacquet module. This one exponent recovers
all scalar actions on the subquotient and lies in the full nonnegative root cone. -/
def TemperedSubquotientScalarStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [T2Space F]
    (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsConnectedReductive G),
    haveI := hG.isAffineHom
    haveI := hG.smooth
    letI : TopologicalSpace (rationalPoints G) := RationalPointFamily.pointTopology
    ∀ [LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)]
      (P M U : GroupScheme (Spec (CommRingCat.of F)))
      (A : CommGroupScheme (Spec (CommRingCat.of F)))
      (p : P ⟶ G) (l : M ⟶ P) (r : U ⟶ P) (a : A.toGrp ⟶ M)
      (hp : IsParabolicSubgroup p) (hl : IsRationalLeviSubgroup l)
      (hr : LeviSubgroup.IsGeometricUnipotentRadical r)
      (hmul : IsIso (subgroupMultiplication l r)) (ha : IsSplitComponent a)
      (π : SmoothRep.{0, u, v} ℂ (rationalPoints G)),
      IsNormalizedExponentTempered hG π →
      ∀ (W : Type w) [AddCommGroup W] [Module ℂ W] [Nontrivial W]
        (σ : Representation ℂ (pointImage (l ≫ p)) W)
        (S : Subrepresentation ((jacquetFunctor p l r hp hr hl hmul).obj π).representation)
        (f : S.toRepresentation.IntertwiningMap σ), Function.Surjective f →
        ∃ χ : rationalPoints A.toGrp →* ℂˣ,
          IsNormalizedJacquetExponent p l r hp hl hr hmul ha π χ ∧
          IsGeneralizedEigencharacter (σ.comp (splitComponentPointsMap (l ≫ p) a)) χ ∧
          (∀ pres : ParabolicRootPresentation p l a,
            Plancherel.SplitTorus.normalizedRealPart ha.isCentralSplitTorus.1.1 χ ∈
              pres.nonnegCone) ∧
          ∀ (t : rationalPoints A.toGrp) (c : ℂ),
            (∀ w, σ (splitComponentPointsMap (l ≫ p) a t) w = c • w) → (χ t : ℂ) = c

end Langlands.Aubert.General.RepresentedParabolic

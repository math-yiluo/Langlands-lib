import Langlands.Representation.Exponents.ArbitraryParabolicTempered
import Langlands.Representation.Classification.Tempered
import Langlands.Representation.Unitary.Basic

/-! # Normalized Jacquet exponents and analytic temperedness -/

open AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Aubert.General.RepresentedParabolic

open GroupScheme

universe u

/-- The weak cone condition for every rational parabolic is equivalent to
analytic temperedness modulo the center of every irreducible subquotient of
an admissible unitarizable representation of finite length. -/
def NormalizedExponentAnalyticTemperedStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] [T2Space F]
    (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsConnectedReductive G),
    haveI := hG.isAffineHom
    letI : TopologicalSpace (rationalPoints G) := RationalPointFamily.pointTopology
    ∀ [LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)]
      (π : SmoothRep.{0,0,u} ℂ (rationalPoints G)),
      π.IsAdmissible → π.HasFiniteLength → IsUnitarizable π.representation →
      (IsNormalizedExponentTempered hG π ↔
        letI : MeasurableSpace (rationalPoints G ⧸ Subgroup.center _) := borel _
        letI : BorelSpace (rationalPoints G ⧸ Subgroup.center _) := ⟨rfl⟩
        ∀ (B τ : SmoothRep.{0,0,u} ℂ (rationalPoints G))
          (i : B.representation.IntertwiningMap π.representation)
          (p : B.representation.IntertwiningMap τ.representation),
          Function.Injective i → Function.Surjective p → τ.IsIrreducible →
            IsTemperedModCenter τ.representation Measure.haar)

end Langlands.Aubert.General.RepresentedParabolic

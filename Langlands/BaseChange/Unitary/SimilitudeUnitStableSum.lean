import Langlands.BaseChange.Unitary.SimilitudeGlobalTests

/-! Positivity of ordinary unit stable sums outside finitely many places. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory MeasureTheory Filter
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.BaseChange.Unitary

/-- Every adelic point is in the specified levels almost everywhere. At a
rational point the ordinary stable sum is then a positive real number for
any compatible orbital measures and any complete list of representatives. -/
def SimilitudeUnitStableSum : Prop :=
  ∀ (k : Type) [Field k] [NumberField k]
    (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {S : Finset (Langlands.Global.FinitePlace k)} (U : SimilitudeTensorLevel k G S),
    (∀ y : AdelicGroupPoints k G, ∀ᶠ v in cofinite, atPlace k G (.inr v) y ∈ U.level v) ∧
    ∀ (i : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G), SimilitudeTraceNormalization k G i →
    ∀ (f : SimilitudeTensorTest k G U) (g : RationalGroupPoints k G),
    ∀ᶠ v in cofinite, ∀ (m : SimilitudeLocalOrbitalMeasures (MonoidHom.id _) (U.localMeasure v))
      (a : SimilitudeFibreRepresentatives (MonoidHom.id _)
        (SimilitudeStablyConjugate (atPlace k G (.inr v) (rational k G g)))),
      ∃ c : ℝ≥0, 0 < c ∧ (∑ s, m.value (f.atFinite v) (a.point s)) = (c : ℂ)

end Langlands.BaseChange.Unitary

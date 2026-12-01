import Langlands.AbelianScheme.SemistableCurve

/-! # Geometric fibres of a semistable curve at arbitrary algebraically closed points -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.AbelianScheme

/-- The fibre of a semistable curve over every geometric point is a semistable curve over
the algebraically closed field of that point, whichever algebraically closed field is used
(Bosch, Lütkebohmert and Raynaud, *Néron models*, §9.2, Definition 6, where the conditions
on the geometric fibres do not depend on the choice of algebraically closed field). The
definition `IsSemistableCurve` asks for these conditions only on the fibre over the
algebraic closure of each residue field. For a semistable curve `x : X ⟶ S`
(`IsSemistableCurve x`), an algebraically closed field `k` and a morphism
`t : Spec k ⟶ S`, the second projection `X ×_S Spec k ⟶ Spec k` satisfies
`IsSemistableCurveOverField`. -/
def SemistableCurveGeometricFibreStatement : Prop :=
  ∀ (S X : Scheme.{u}) (x : X ⟶ S), IsSemistableCurve x →
    ∀ (k : Type u) [Field k] [IsAlgClosed k] (t : Spec (.of k) ⟶ S),
      IsSemistableCurveOverField (pullback.snd x t)

end Langlands.AbelianScheme

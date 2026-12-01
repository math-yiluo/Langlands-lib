import Langlands.AbelianScheme.NodalNormalization
import Langlands.AbelianScheme.SemistableCurve

/-! # Semistable curves over an algebraically closed field are nodal pinchings -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.AbelianScheme

/-- A proper semistable curve over an algebraically closed field is obtained from the
normalizations of its irreducible components by glueing, at each ordinary double point, the
two points lying over it: it carries a `NodalNormalization` (Bosch, Lütkebohmert and Raynaud,
*Néron models*, §9.2, Example 8 and its proof; the Stacks Project, Tags 0C1J, 0C1X, 0CBW). -/
def SemistableNormalizationStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (X : Scheme.{u}) (p : X ⟶ Spec (.of k)),
    IsProper p → IsSemistableCurveOverField p → Nonempty (NodalNormalization p)

end Langlands.AbelianScheme

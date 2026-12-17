import Langlands.GroupScheme.Lie.FiniteFreeAlgebraUnitsLie
import Langlands.GroupScheme.Loop.CosetMap
import Langlands.Ngo.LinearSpringer.SpectralOrder
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Geometric points of the normalized unit group Grassmannian -/

universe u

open CategoryTheory Langlands.GroupScheme

namespace Langlands.Ngo.LinearSpringer

/-- Extension of an algebraically closed ground field to another algebraically closed
field is surjective on loop cosets and framed torsors for the units of the normalization. -/
def BranchGrassmannianStatement : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] (P : Polynomial (PowerSeries k)),
    P.Monic → 0 < P.natDegree → (genericPolynomial P).Separable →
    Nonempty (Module.Basis (Fin P.natDegree) (PowerSeries k) (normalization P)) ∧
    ∀ {n : ℕ} (b : Module.Basis (Fin n) (CommRingCat.of (PowerSeries k)) (normalization P))
      (L : Type u) [Field L] [Algebra k L] [IsAlgClosed L]
      (f : CommAlgCat.of k k ⟶ CommAlgCat.of k L),
      let J := FiniteFreeAlgebraUnits.groupScheme b
      Function.Surjective (Loop.mapCosets (k := CommRingCat.of k) J f) ∧
        Function.Surjective (Loop.mapGrassmannian (k := CommRingCat.of k) J f)

end Langlands.Ngo.LinearSpringer

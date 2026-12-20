import WeilConjectures.WeilSheaf.GeometricFiberPullback
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! # Irreducibility under Weil realization -/

universe u

open AlgebraicGeometry AlgebraicGeometry.ProEtale CategoryTheory
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

/-- The canonical Weil sheaf of an irreducible arithmetic local system
on a smooth irreducible affine is irreducible among lisse Weil sheaves. -/
def LisseRealizationStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (X : Scheme.{u}) [X.Over (Spec (.of k))] [IsAffine X] [IrreducibleSpace X]
    [Smooth (X ↘ Spec (.of k))] [IsSeparated (X ↘ Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] [QuasiCompact (X ↘ Spec (.of k))]
    (H : AdicSheaf ℓ X) (h : IsIrreducibleAdicLocalSystem H),
    (WeilSheaf.geometricFiberPullback (k₀ := k) h.1).IsIrreducibleLisse

end Langlands.Geometry.Perverse

import Langlands.Stabilization.Descent.DescentCases
import Langlands.Stabilization.Descent.DescentTriangular

/-! # Support before cancellation in the global descent expansion -/

noncomputable section
namespace Langlands.Stabilization.Descent

open Global GeometricCoefficients GeometricCoefficients.System.Parameters
open DescentTriangular
open scoped Classical

universe u

namespace DescentSupported

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
  {S : System.{u} F V} (P : S.Parameters) (R : P.Places) (D : P.Centralizers)

abbrev Scalars := ∀ i : S.Inner, (P.data i.val).Param → ℂ

/-- Scalar multiples taken before summing along any norm fibre. -/
def scaled (a : Scalars P) : Family P := fun i x => a i x • P.descended R D i x

/-- The four tests applied before the sum over proper data. -/
def Supported (L : P.SplitModels D) (K : P.Characters) (i : S.I)
    (x : (P.data i).Param) : Prop :=
  (∀ h : (S.input i).X.QuasiSplitInner, P.descended R D ⟨i, h⟩ x ≠ 0 →
    P.DescentLocus R D L K i x) ∧
  ∀ j y, (P.norm i j).onStab y = x →
    ((S.family i).term j).weightedMap (P.descended R D (S.child i j) y) ≠ 0 →
    P.DescentLocus R D L K i x

end DescentSupported

open DescentSupported

/-- MW VII.3.7 at individual terms and for arbitrary parameter-dependent
multipliers, in particular either component convention. -/
def DescentSupportedStatement : Prop :=
  TransferSupportStatement.{u} → LevelComparisonStatement.{u} →
  EllipticSupportStatement.{u} → DiagramCharacterStatement.{u} → DescentCasesStatement.{u} →
  ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)} {S : System.{u} F V}
    (P : S.Parameters) (R : P.Places) (D : P.Centralizers) (L : P.SplitModels D)
    (K : P.Characters), P.SupportData R D L K →
    (∀ i x, (R i).Good x → Supported P R D L K i x) ∧
    ∀ a : Scalars P,
      (∀ i x, (R i).Good x → ¬ P.DescentLocus R D L K i x →
        (P.data i).invariant x = 0 ∧
        (∀ j, P.term i j (scaled P R D a (S.child i j)) x = 0) ∧
        sum P (scaled P R D a) i x = 0) ∧
      (Matches P R (scaled P R D a) ↔
        ∀ i x, P.DescentLocus R D L K i x → x ∉ (P.data i).exceptional →
          (P.data i).invariant x = sum P (scaled P R D a) i x)

end Langlands.Stabilization.Descent

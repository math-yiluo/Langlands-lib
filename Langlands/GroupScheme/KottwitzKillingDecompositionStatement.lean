import Langlands.GroupScheme.KottwitzTraceReductionStatement

/-! # Comparing the full Killing forms before passing to filled diagonals -/

noncomputable section
open AlgebraicGeometry
universe u
namespace Langlands.GroupScheme
open scoped Lie.FieldLie

/-- The two Killing forms of an inner pair over a nonarchimedean local field
compare by trace-zero summands, with the parity prescribed by the split ranks. -/
def KottwitzKillingDecompositionStatement : Prop :=
  ∀ {K : Type u} [Field K] [CharZero K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (G : GroupScheme (Spec (CommRingCat.of K)))
    [IsAffineHom G.X.hom] (_ : IsConnectedReductive G) (_ : ¬ IsQuasiSplit G)
    (q : QuasiSplitInnerForm G) [IsAffineHom q.model.X.hom],
    ∃ (k : ℕ) (z : ℤ), ((splitRank q.model).toNat : ℤ) - (splitRank G).toNat = k + 2 * z ∧
      KottwitzHilbert.TraceDecomposition k
        (fun x : Additive (lieKernel q.model K) => killingForm K _ x x)
        (fun y : Additive (lieKernel G K) => killingForm K _ y y)

/-- A comparison before removing the radical implies a comparison of filled diagonals. -/
def KottwitzKillingDecompositionReductionStatement : Prop :=
  KottwitzKillingDecompositionStatement.{u} → KottwitzTraceCondition.{u}

end Langlands.GroupScheme

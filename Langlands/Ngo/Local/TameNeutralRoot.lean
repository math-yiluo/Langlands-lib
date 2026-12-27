import Langlands.Ngo.Local.TameTorusQuotient
import Mathlib.FieldTheory.IsAlgClosed.Basic

namespace Langlands.Ngo.Local

open Langlands.LocalField.TameLaurent

universe u v w

/-- A neutral equivariant point has a neutral equivariant `n`th root for
every period `n` of the lattice action invertible in the residue field. -/
def TameNeutralRootStatement : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k]
    {F : Type v} [Field F] [Algebra (LaurentSeries k) F] [Algebra (PowerSeries k) F]
    [IsScalarTower (PowerSeries k) (LaurentSeries k) F]
    [FiniteDimensional (LaurentSeries k) F]
    {c : Coordinates k F} {ζ : kˣ} {σ : F ≃ₐ[LaurentSeries k] F}
    {M : Type w} [AddCommGroup M] [Module.Free ℤ M]
    {s : Module.End ℤ M} {n : ℕ},
    (n : k) ≠ 0 → s ^ n = 1 → IsGenerator c ζ σ →
    ∀ p : Multiplicative M →* Fˣ, p ∈ tameTorus s σ → tameNeutral c s p →
      ∃ q : Multiplicative M →* Fˣ, q ∈ tameTorus s σ ∧ tameNeutral c s q ∧ q ^ n = p

end Langlands.Ngo.Local

import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.Length
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Quotient.Basic

/-! # Colength of a full lattice on the disc -/

namespace Langlands.CommutativeAlgebra

universe u v w z

/-- For an injection between finite free modules of the same rank over `K[[t]]`,
the order of its determinant equals both the colength and the `K`-dimension
of its cokernel. -/
def PowerSeriesIndexStatement : Prop :=
  ∀ {K : Type u} [Field K] {M : Type v} {N : Type w}
    [AddCommGroup M] [AddCommGroup N] [Module (PowerSeries K) M]
    [Module (PowerSeries K) N] [Module K N] [IsScalarTower K (PowerSeries K) N]
    {ι : Type z} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι (PowerSeries K) M) (c : Module.Basis ι (PowerSeries K) N)
    (f : M →ₗ[PowerSeries K] N), Function.Injective f →
      Module.Finite K (N ⧸ LinearMap.range f) ∧
      Module.length (PowerSeries K) (N ⧸ LinearMap.range f) =
        ↑(Module.finrank K (N ⧸ LinearMap.range f)) ∧
      (LinearMap.toMatrix b c f).det.order =
        ↑(Module.finrank K (N ⧸ LinearMap.range f))

end Langlands.CommutativeAlgebra

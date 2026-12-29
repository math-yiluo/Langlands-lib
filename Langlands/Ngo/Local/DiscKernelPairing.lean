import Langlands.Ngo.Local.DiscCharpolyOrder
import Mathlib.RingTheory.LaurentSeries

/-! # Pairing the two integral kernels over the disc -/

universe u v
open Matrix

namespace Langlands.Ngo.Local

/-- The rank losses of the matrix and of the pairing of its integral
kernels both contribute to the order of the characteristic coefficient. -/
def DiscKernelPairingStatement : Prop :=
  ∀ {k : Type u} [Field k] {ι : Type v} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (PowerSeries k)) (r c d : ℕ),
    (A.map (algebraMap (PowerSeries k) (LaurentSeries k))).rank + r = Fintype.card ι →
    (A.map PowerSeries.constantCoeff).rank + r + d ≤ Fintype.card ι →
    (∀ V H : Matrix ι (Fin r) (PowerSeries k), A * V = 0 → Aᵀ * H = 0 →
      ((Hᵀ * V).map PowerSeries.constantCoeff).rank + c ≤ r) →
    PowerSeries.X ^ (c + d) ∣ A.charpoly.coeff r

end Langlands.Ngo.Local

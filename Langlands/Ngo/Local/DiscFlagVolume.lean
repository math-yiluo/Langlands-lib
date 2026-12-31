import Langlands.Ngo.Local.DiscCharpolyOrder

/-! # A volume bound for lattices over the disc -/

universe u v
open Matrix

namespace Langlands.Ngo.Local

/-- A uniformizer in the transformed pairing, together with a loss of
rank on the two normalized kernels, gives a bound for the volume of the
lattices in terms of a characteristic coefficient. -/
def DiscFlagVolumeStatement : Prop :=
  ∀ {k : Type u} [Field k] {ι : Type v} [Fintype ι] [DecidableEq ι]
    (A P Q : Matrix ι ι (PowerSeries k)) (r N h c s : ℕ),
    let t := (PowerSeries.X : PowerSeries k)
    Fintype.card ι = r + 2 * N → A.rank = 2 * N →
    t ^ (2 * s) * (Q.det * P.det) ∣ t ^ (2 * (h * Fintype.card ι + N)) →
    (∃ B : Matrix ι ι (PowerSeries k), Q * A * P = t ^ (2 * h + 1) • B) →
    (∀ V W : Matrix ι (Fin r) (PowerSeries k), A * (P * V) = 0 → (Wᵀ * Q) * A = 0 →
      ∃ D : Matrix (Fin r) (Fin r) (PowerSeries k),
        (Wᵀ * Q) * (P * V) = t ^ (2 * h) • D ∧
        (D.map PowerSeries.constantCoeff).rank + c ≤ r) →
    t ^ (c + 2 * s) ∣ A.charpoly.coeff r

end Langlands.Ngo.Local

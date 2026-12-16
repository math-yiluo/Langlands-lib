import Langlands.Shimura.PEL.HarrisKottwitzCornerMultiplicity

/-! # The determinant character determined by one corner per factor -/
namespace Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod

universe u v t

/-- In a representation of a finite product of matrix algebras, the dimension of the
image of one diagonal matrix unit per factor gives the exponent of its determinant. -/
def DetOfFinrankCornerStatement : Prop :=
  ∀ {k : Type u} {X : Type v} {S : Type t} [Field k] [AddCommGroup X] [Module k X]
    [Module.Finite k X] [Fintype S] [DecidableEq S] {n : ℕ}
    (a : (S → Matrix (Fin n) (Fin n) k) →ₐ[k] Module.End k X)
    (w : S → ℕ) (i : S → Fin n),
    (∀ s, Module.finrank k (LinearMap.range (a (splitUnit k s (i s) (i s)))) = w s) →
    ∀ x, LinearMap.det (a x) = ∏ s, (x s).det ^ w s

end Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod

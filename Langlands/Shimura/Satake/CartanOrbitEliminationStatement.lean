import Langlands.Shimura.Satake.CartanSatake

/-! # Elimination with a twisted coefficient relation -/

set_option autoImplicit false

namespace Langlands.Shimura.SatakeAlgebra

variable {Ω : Type*} [Field Ω] {Λ : Type*} [AddCommGroup Λ] {W : Type*}

/-- The coefficient at `act s l` is the coefficient at `l` multiplied by the unit
`factor s l`. -/
def HasTwistedCoefficients (act : W → Λ → Λ) (factor : W → Λ → Ωˣ)
    (P : AddMonoidAlgebra Ω Λ) : Prop :=
  ∀ s l, P.coeff (act s l) = (factor s l : Ω) * P.coeff l

variable {G : Type*} [Group G] {K B : Subgroup G} {ν : IwasawaValuation K B Λ}

/-- Suppose every lattice point has a dominant translate. If an `Ω`-submodule `R` contains
a triangular element satisfying the twisted coefficient relation at each dominant point of
`S`, it contains all elements supported in `S` satisfying the same relation. -/
def CartanOrbitEliminationStatement (C : CartanDatum ν)
    (act : W → Λ → Λ) (factor : W → Λ → Ωˣ) : Prop :=
  (∀ l, ∃ s, act s l ∈ C.D) →
  ∀ (S : Set Λ) (R : Submodule Ω (AddMonoidAlgebra Ω Λ)),
    (∀ μ ∈ C.D, μ ∈ S → ∃ Q ∈ R,
      HasTwistedCoefficients act factor Q ∧ Q.coeff μ ≠ 0 ∧
        ∀ l, Q.coeff l ≠ 0 → l ∈ S ∧ C.le l μ) →
    ∀ P : AddMonoidAlgebra Ω Λ, HasTwistedCoefficients act factor P →
      (∀ l, P.coeff l ≠ 0 → l ∈ S) → P ∈ R

end Langlands.Shimura.SatakeAlgebra

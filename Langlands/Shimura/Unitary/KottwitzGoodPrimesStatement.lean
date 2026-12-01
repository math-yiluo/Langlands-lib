import Langlands.Shimura.Unitary.KottwitzChart
import Langlands.Shimura.Levels

/-! # Almost every prime is a Kottwitz good prime for a compact open level

The statement `KottwitzGoodPrimesCofiniteStatement σ` says that for every compact open
subgroup `J` of the finite adelic similitude group of the unitary data `σ`, all but finitely
many rational primes `ℓ` satisfy Kottwitz's conditions (a) and (b)
(`KottwitzUnramified.IsKottwitzGoodPrime`). See `KottwitzGoodPrimesStatement.md`.
-/

noncomputable section

open NumberField

set_option autoImplicit false

universe u v w

namespace Langlands.Shimura.KottwitzUnramified

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {n : ℕ} (σ : CentralSimpleUnitaryData E K A n) [Module.Finite ℚ A]

/-- **Good primes of a compact open level** (Kottwitz 1992, pp. 655–656). For every compact
open subgroup `J` of `G(𝔸_f)`, where `G` is the similitude group of the unitary data `σ`,
there is a finite set `S` of rational primes such that every prime `ℓ ∉ S` is a Kottwitz good
prime for `J`: the CM field is unramified at `ℓ`, a standard unramified chart exists at `ℓ`,
and under the splitting `G(𝔸_f) ≃ G(ℚ_ℓ) × G(𝔸_f^ℓ)` the level `J` is a product `K_ℓ × K^ℓ`
whose `ℓ`-component `K_ℓ` is the level of a standard unramified chart. -/
def KottwitzGoodPrimesCofiniteStatement : Prop :=
  ∀ J : CompactOpenLevel σ.rationalInvolution.FiniteAdelicPoints,
    ∃ S : Finset ℕ, ∀ (ℓ : ℕ) (hℓ : ℓ.Prime), ℓ ∉ S → IsKottwitzGoodPrime σ J.subgroup ℓ hℓ

end Langlands.Shimura.KottwitzUnramified

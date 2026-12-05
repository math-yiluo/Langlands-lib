import Langlands.Shimura.Satake.ChartFiniteCosets

/-! # Cartan data of an unramified chart

`chartCartanDatum` packages the Cartan decomposition, minor bounds, and finiteness of
double cosets for the chart Iwasawa valuation.
-/

noncomputable section

open NumberField IsDedekindDomain

set_option autoImplicit false

universe u v w

namespace Langlands.Shimura.KottwitzUnramified.Satake

open SatakeAlgebra

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {p : HeightOneSpectrum (𝓞 ℚ)} {n : ℕ}

/-- The double cosets of the chart level, with dominant representatives and triangular
Iwasawa support. -/
def chartCartanDatum (c : UnramifiedChart σ p n) (hp : IsUnramifiedAt p K) (hn : 0 < n) :
    CartanDatum (chartValuation c hp hn) where
  D := dominant E K p n
  le := dominanceLe E K p n
  le_refl := dominanceLe_refl
  le_trans := dominanceLe_trans
  le_antisymm := dominanceLe_antisymm
  finite_le := finite_dominant_le
  t μ := c.cocharPoint μ
  val_t μ _ := chartValuation_cocharPoint c hp hn μ
  cover q := by
    obtain ⟨μ, hμ, k₁, hk₁, k₂, hk₂, hg⟩ := exists_cartan c hp (Quotient.out q)
    refine ⟨μ, hμ, ⟨⟨k₁, hk₁⟩, ?_⟩⟩
    rw [← QuotientGroup.out_eq' q, hg, QuotientGroup.eq]
    rw [show (k₁ * (c.cocharPoint μ : LocalPoints σ p))⁻¹ *
      (k₁ * (c.cocharPoint μ : LocalPoints σ p) * k₂) = k₂ by group]
    exact hk₂
  le_of_mem μ hμ q hq := by
    obtain ⟨k, rfl⟩ := hq
    rw [IwasawaValuation.coset_mk]
    exact chartValuation_dominanceLe c hp hn hμ k.2
  finite_cosets μ _ := finite_doubleCosets c hp μ

end Langlands.Shimura.KottwitzUnramified.Satake

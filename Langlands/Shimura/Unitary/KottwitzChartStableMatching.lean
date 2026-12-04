import Langlands.Shimura.Unitary.KottwitzStableOrbitalMatching

/-! # Stable orbital matching on families of unramified charts

Kottwitz's comparison (5.2) of *On the λ-adic representations associated to some simple Shimura
varieties*, Invent. Math. 108 (1992), §5, printed pp. 662–663, uses the stable orbital matching
`StableOrbitalMatchingIdentity` of the cocharacter test function `φ_j` and its spherical
base-change image `f_j` at every positive Frobenius power `j`. This module names that hypothesis
on a chart and on a family of charts:

* `ChartStableOrbitalMatching hΦ nfun c θ`: at the unramified chart `c` and `θ : ℂ → ℚ̄_p`,
  `StableOrbitalMatchingIdentity B` holds for every `j > 0`, every test datum
  `D : TestDatum c θ nfun j` and every spherical base change `B` for `D`.
* `ChartFamily σ n`: a predicate on the unramified charts of rank `n` at every rational prime;
  `ChartFamily.all σ n` is the family of all of them, and `ChartFamily.IsInfinite` says that
  outside every finite set of numbers there is a prime at which the family contains every chart.
* `StableOrbitalMatchingOn hΦ nfun 𝒢`: `ChartStableOrbitalMatching` at every chart of the family
  `𝒢` and every `θ`.

See `KottwitzChartStableMatching.md`.
-/

noncomputable section

open NumberField

set_option autoImplicit false

universe u v w uU

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]

/-! ## The matching at one chart -/

section Chart

variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable {Φ : (E →+* ℝ) → (K →+* ℂ)}

/-- **Stable orbital matching at a chart.** At the unramified chart `c` at `p` and the
embedding `θ : ℂ → ℚ̄_p`, for the CM-type section `Φ` and the signature function `nfun`, the
signed stable orbital matching `StableOrbitalMatchingIdentity B` of Kottwitz's `φ_j` and `f_j`
holds for every `j > 0`, every test datum `D : TestDatum c θ nfun j` and every spherical base
change `B : SphericalBaseChange hΦ D`. -/
def ChartStableOrbitalMatching (hΦ : IsCMSection E K Φ) (nfun : (K →+* ℂ) → ℕ)
    (c : UnramifiedChart σ (rationalPrimePlace p) n) (θ : ℂ →+* PadicAlgCl p) : Prop :=
  ∀ j : ℕ, 0 < j → ∀ (D : TestDatum.{u, v, w, uU} c θ nfun j) (B : SphericalBaseChange hΦ D),
    StableOrbitalMatchingIdentity B

end Chart

/-! ## Families of charts -/

/-- **A family of unramified charts.** At every rational prime `p`, a predicate on the
unramified charts `UnramifiedChart σ (rationalPrimePlace p) n` of rank `n` at `p`. -/
abbrev ChartFamily (σ : SecondKindInvolution E K A) (n : ℕ) :=
  ∀ (p : ℕ) [Fact p.Prime], UnramifiedChart σ (rationalPrimePlace p) n → Prop

namespace ChartFamily

variable {σ : SecondKindInvolution E K A} {n : ℕ}

/-- The family of all unramified charts of rank `n`. -/
def all (σ : SecondKindInvolution E K A) (n : ℕ) : ChartFamily σ n :=
  fun _ _ _ => True

/-- **Infinite chart families.** For every finite set `T` of natural numbers there is a prime
`p ∉ T` such that every unramified chart at `p` belongs to the family `𝒢`. -/
def IsInfinite (𝒢 : ChartFamily σ n) : Prop :=
  ∀ T : Finset ℕ, ∃ (p : ℕ) (_ : Fact p.Prime), p ∉ T ∧
    ∀ c : UnramifiedChart σ (rationalPrimePlace p) n, 𝒢 p c

omit [IsScalarTower E K A] [Module.Finite ℚ A] in
/-- The family of all charts is infinite: there are primes outside every finite set. -/
theorem isInfinite_all : (all σ n).IsInfinite := by
  intro T
  obtain ⟨p, hle, hp⟩ := Nat.exists_infinite_primes (T.sup id + 1)
  refine ⟨p, ⟨hp⟩, fun hpT => ?_, fun _ => trivial⟩
  have : p ≤ T.sup id := Finset.le_sup (f := id) hpT
  omega

end ChartFamily

section Family

variable {σ : SecondKindInvolution E K A} {n : ℕ}
variable {Φ : (E →+* ℝ) → (K →+* ℂ)}

/-- **Stable orbital matching on a family of charts.** For every prime `p`, every unramified
chart `c` at `p` in the family `𝒢` and every embedding `θ : ℂ → ℚ̄_p`, the matching
`ChartStableOrbitalMatching hΦ nfun c θ` holds: `StableOrbitalMatchingIdentity B` for every
`j > 0`, every test datum `D : TestDatum c θ nfun j` and every spherical base change `B`. -/
def StableOrbitalMatchingOn (hΦ : IsCMSection E K Φ) (nfun : (K →+* ℂ) → ℕ)
    (𝒢 : ChartFamily σ n) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (c : UnramifiedChart σ (rationalPrimePlace p) n), 𝒢 p c →
    ∀ θ : ℂ →+* PadicAlgCl p, ChartStableOrbitalMatching.{u, v, w, uU} hΦ nfun c θ

/-- The matching on the family of all charts is the matching at every chart. -/
theorem stableOrbitalMatchingOn_all_iff (hΦ : IsCMSection E K Φ) (nfun : (K →+* ℂ) → ℕ) :
    StableOrbitalMatchingOn.{u, v, w, uU} hΦ nfun (ChartFamily.all σ n) ↔
      ∀ (p : ℕ) [Fact p.Prime] (c : UnramifiedChart σ (rationalPrimePlace p) n)
        (θ : ℂ →+* PadicAlgCl p), ChartStableOrbitalMatching.{u, v, w, uU} hΦ nfun c θ :=
  ⟨fun h p _ c θ => h p c trivial θ, fun h p _ c _ θ => h p c θ⟩

end Family

end Langlands.Shimura.KottwitzLocal

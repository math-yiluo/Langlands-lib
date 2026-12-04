import Langlands.Shimura.Unitary.KottwitzStableOrbitalMatching
import Langlands.Shimura.Unitary.SplitPlaceConjugatePair
import Langlands.Shimura.Unitary.NonsplitCompletionChart
import Langlands.Global.Arithmetic.HarrisSplitPlaceNeConjPlaceProof

/-! # Kottwitz's stable orbital matching at the split charts -/

noncomputable section

open NumberField

set_option autoImplicit false

universe u v w uU

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified KottwitzDual Langlands.Global Langlands.Global.AdelicFunctoriality

/-- Every place of the totally real field `E` above the rational prime `p` splits in the
quadratic extension `K`, in the sense of `FiniteUnitary.IsSplitPlace`. -/
def IsSplitAbovePrime (E : Type u) (K : Type v) [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K] [Algebra E K]
    [Algebra.IsQuadraticExtension E K] (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ v : FinitePlacesAbove E (rationalPrimePlace p), FiniteUnitary.IsSplitPlace E K v.1

/-- Kottwitz's stable orbital matching (5.2) at every unramified chart above a rational
prime `p` such that every place of `E` above `p` splits in `K`: for every chart, every
embedding `θ`, every Hodge type, every positive Frobenius power `j`, every test datum and
every spherical base change, `StableOrbitalMatchingIdentity B` holds. -/
def SplitChartStableOrbitalMatchingStatement : Prop :=
  ∀ (E : Type u) (K : Type v) (A : Type w) [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K] [Algebra E K]
    [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
    [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    [Module.Finite ℚ A] (σ : SecondKindInvolution E K A) (n p : ℕ) [Fact p.Prime],
    IsSplitAbovePrime E K p →
    ∀ (c : UnramifiedChart σ (rationalPrimePlace p) n) (θ : ℂ →+* PadicAlgCl p)
      (Φ : (E →+* ℝ) → (K →+* ℂ)) (hΦ : IsCMSection E K Φ) (nfun : (K →+* ℂ) → ℕ)
      (j : ℕ) (D : TestDatum.{u, v, w, uU} c θ nfun j) (B : SphericalBaseChange hΦ D),
      StableOrbitalMatchingIdentity B

/-- The same matching at the primes `p` that split in an imaginary quadratic subfield
`K₀` of `K` (`Harris.IsSplitImaginaryQuadratic`), the form of Harris's CM towers. -/
def SplitImaginaryQuadraticStableOrbitalMatchingStatement : Prop :=
  ∀ (E : Type u) (K : Type v) (A : Type w) [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K] [Algebra E K]
    [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
    [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    [Module.Finite ℚ A] (σ : SecondKindInvolution E K A) (n p : ℕ) [Fact p.Prime]
    (K₀ : IntermediateField ℚ K), Harris.IsSplitImaginaryQuadratic p K₀ →
    ∀ (c : UnramifiedChart σ (rationalPrimePlace p) n) (θ : ℂ →+* PadicAlgCl p)
      (Φ : (E →+* ℝ) → (K →+* ℂ)) (hΦ : IsCMSection E K Φ) (nfun : (K →+* ℂ) → ℕ)
      (j : ℕ) (D : TestDatum.{u, v, w, uU} c θ nfun j) (B : SphericalBaseChange hΦ D),
      StableOrbitalMatchingIdentity B

section SplitImaginaryQuadratic

variable {E : Type u} {K : Type v} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K] [Algebra E K]
  [Algebra.IsQuadraticExtension E K]

/-- If `p` splits in an imaginary quadratic subfield `K₀` of `K`, then every place of `E`
above `p` splits in `K`: a place of `K` above `p` differs from its CM conjugate, and both
lie above the same place of `E`. -/
theorem isSplitAbovePrime_of_isSplitImaginaryQuadratic (p : ℕ) [Fact p.Prime]
    (K₀ : IntermediateField ℚ K) (h : Harris.IsSplitImaginaryQuadratic p K₀) :
    IsSplitAbovePrime E K p := by
  intro v
  have : IsCMField K := IsCMField.ofCMExtension E K
  by_contra hns
  let q : FinitePlacesAbove K v.1 := placeAbove K v.1
  have hq : q.1.asIdeal.LiesOver v.1.asIdeal := q.2
  have hv : v.1.asIdeal.LiesOver (rationalPrimePlace p).asIdeal := v.2
  have hc : (Harris.conjPlace K q.1).asIdeal.LiesOver v.1.asIdeal :=
    FiniteUnitary.conjPlace_liesOver_of_liesOver v.1 q.1
  have hpv : (p : 𝓞 E) ∈ v.1.asIdeal := by
    have h0 := (Ideal.mem_of_liesOver v.1.asIdeal (rationalPrimePlace p).asIdeal
      (p : 𝓞 ℚ)).mp (natCast_mem_rationalPrimePlace p)
    rwa [map_natCast] at h0
  have hpq : (p : 𝓞 K) ∈ q.1.asIdeal := by
    have h0 := (Ideal.mem_of_liesOver q.1.asIdeal v.1.asIdeal (p : 𝓞 E)).mp hpv
    rwa [map_natCast] at h0
  have hne := Harris.splitPlaceNeConjPlace.{v} p K K₀ q.1 h hpq
  have h₁ := FiniteUnitary.eq_placeAbove_of_nonsplit v.1 hns q
  have h₂ := FiniteUnitary.eq_placeAbove_of_nonsplit v.1 hns ⟨Harris.conjPlace K q.1, hc⟩
  exact hne (congrArg Subtype.val (h₁.trans h₂.symm))

end SplitImaginaryQuadratic

/-- The split-imaginary-quadratic form follows from the split-chart form. -/
theorem splitImaginaryQuadraticStableOrbitalMatching_of_splitChart
    (h : SplitChartStableOrbitalMatchingStatement.{u, v, w, uU}) :
    SplitImaginaryQuadraticStableOrbitalMatchingStatement.{u, v, w, uU} := by
  intro E K A _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ σ n p _ K₀ hK₀ c θ Φ hΦ nfun j D B
  exact h E K A σ n p (isSplitAbovePrime_of_isSplitImaginaryQuadratic p K₀ hK₀)
    c θ Φ hΦ nfun j D B

end Langlands.Shimura.KottwitzLocal

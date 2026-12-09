import Langlands.Shimura.Unitary.KottwitzSplitChartMatchingReduction
import Langlands.Shimura.Unitary.KottwitzSplitChartFamily
import Langlands.Shimura.Unitary.KottwitzSplitChartPoints

noncomputable section

open NumberField MeasureTheory
open scoped BigOperators TensorProduct

set_option autoImplicit false

universe u v w uU

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified KottwitzDual BaseChange TraceFormula
open Langlands.Global Langlands.Global.AdelicFunctoriality

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]

/-! ## Regularity at one place -/

section OnePlace

variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]

/-- **Regularity at one place.** The point `x` of the group at `p` is regular at the place `w`
of `K` above `p`, read in the unramified chart `c`: the matrix of `x` at `w` has a separable
characteristic polynomial, that is, `n` distinct eigenvalues in an algebraic closure of `K_w`.
For the image of a rational point this is the separability of its reduced characteristic
polynomial over `K`, read at `w`; it asks nothing at the other places above `p`. -/
def IsRegularAtPlace (c : UnramifiedChart σ (rationalPrimePlace p) n)
    (w : FinitePlacesAbove K (rationalPrimePlace p))
    (x : LocalPoints σ (rationalPrimePlace p)) : Prop :=
  (chartEquiv c.charts (x.1.1 : BaseField p ⊗[ℚ] A) w).charpoly.Separable

end OnePlace

/-! ## The matching at the regular semisimple elements -/

section Regular

variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
variable {Φ : (E →+* ℝ) → (K →+* ℂ)} {hΦ : IsCMSection E K Φ}
variable {nfun : (K →+* ℂ) → ℕ} {j : ℕ} {D : TestDatum.{u, v, w, uU} c θ nfun j}

private local instance (F : PadicField.{uU} p) : CharZero F.Carrier :=
  Algebra.charZero_of_charZero (Padic p) F.Carrier

/-- **The stable orbital matching at the regular semisimple elements.** The clauses
`StableOrbitalMatchingAt B gamma` of `StableOrbitalMatchingIdentity B` at the elements `gamma`
of the base group that are regular semisimple in the geometric chart of the test datum. -/
def RegularStableOrbitalMatchingIdentity (B : SphericalBaseChange hΦ D) : Prop :=
  IsUnramifiedAt (rationalPrimePlace p) K → 0 < j →
    ∀ gamma : LocalPoints σ (rationalPrimePlace p),
      IsRegularSemisimple D.geometric gamma → StableOrbitalMatchingAt B gamma

end Regular

section Chart

variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable {Φ : (E →+* ℝ) → (K →+* ℂ)}

/-- **Regular stable orbital matching at a chart**: `RegularStableOrbitalMatchingIdentity B`
for every `j > 0`, every test datum of degree `j` at the chart `c` and `θ`, and every spherical
base change `B` for it. -/
def ChartRegularStableOrbitalMatching (hΦ : IsCMSection E K Φ) (nfun : (K →+* ℂ) → ℕ)
    (c : UnramifiedChart σ (rationalPrimePlace p) n) (θ : ℂ →+* PadicAlgCl p) : Prop :=
  ∀ j : ℕ, 0 < j → ∀ (D : TestDatum.{u, v, w, uU} c θ nfun j) (B : SphericalBaseChange hΦ D),
    RegularStableOrbitalMatchingIdentity B

end Chart

section Family

variable {σ : SecondKindInvolution E K A} {n : ℕ}
variable {Φ : (E →+* ℝ) → (K →+* ℂ)}

/-- **Regular stable orbital matching on a family of charts.** -/
def RegularStableOrbitalMatchingOn (hΦ : IsCMSection E K Φ) (nfun : (K →+* ℂ) → ℕ)
    (𝒢 : ChartFamily σ n) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (c : UnramifiedChart σ (rationalPrimePlace p) n), 𝒢 p c →
    ∀ θ : ℂ →+* PadicAlgCl p, ChartRegularStableOrbitalMatching.{u, v, w, uU} hΦ nfun c θ

end Family

/-- **The regular matching holds on the split chart family.** At every prime `p` such that
every place of `E` above `p` splits in `K`, every chart and every `θ`, the matching holds at
the regular semisimple elements. It is `SplitChartRegularStableOrbitalMatchingStatement`
read on the family `ChartFamily.splitAbovePrime`. -/
def RegularStableOrbitalMatchingOnSplitStatement : Prop :=
  ∀ (E : Type u) (K : Type v) (A : Type w) [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K] [Algebra E K]
    [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
    [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    [Module.Finite ℚ A] (σ : SecondKindInvolution E K A) (n : ℕ)
    (Φ : (E →+* ℝ) → (K →+* ℂ)) (hΦ : IsCMSection E K Φ) (nfun : (K →+* ℂ) → ℕ),
    RegularStableOrbitalMatchingOn.{u, v, w, uU} hΦ nfun (ChartFamily.splitAbovePrime σ n)

/-- **Regularity at one place gives regularity in every geometric chart.** Let `x` be the
image at `p` of a rational point `g` of the similitude group, and let `x'` be its image at a
second prime `p'`. If `x` is regular at one place `w` above `p`, then `x'` is regular
semisimple in every geometric chart at `p'`: the reduced characteristic polynomial of `g` over
`K` is separable because it is separable over `K_w`. -/
def RegularAtPlaceRationalStatement : Prop :=
  ∀ (E : Type u) (K : Type v) (A : Type w) [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K] [Algebra E K]
    [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
    [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    [Module.Finite ℚ A] (σ : SecondKindInvolution E K A) (n p p' : ℕ) [Fact p.Prime]
    [Fact p'.Prime] (c : UnramifiedChart σ (rationalPrimePlace p) n)
    (w : FinitePlacesAbove K (rationalPrimePlace p))
    (c' : UnramifiedChart σ (rationalPrimePlace p') n) (θ' : ℂ →+* PadicAlgCl p')
    (C' : GeometricChart c' θ') (g : σ.rationalInvolution.Points ℚ),
    IsRegularAtPlace c w
        (σ.rationalInvolution.pointsMap (Algebra.ofId ℚ (BaseField p)) g) →
      IsRegularSemisimple C'
        (σ.rationalInvolution.pointsMap (Algebra.ofId ℚ (BaseField p')) g)

end Langlands.Shimura.KottwitzLocal

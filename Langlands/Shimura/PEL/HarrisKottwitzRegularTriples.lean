import Langlands.Algebra.ReducedCharpoly
import Langlands.Shimura.PEL.HarrisKottwitzTripleLocal
import Langlands.Shimura.Unitary.KottwitzRegularStableMatching

/-! # The regular elliptic triple index and one-place support -/

noncomputable section

open NumberField
open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Shimura.KottwitzLocal Langlands.Shimura.KottwitzUnramified

set_option autoImplicit false

universe u

namespace Langlands.Shimura.PEL.KottwitzPointCount

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)

local notation "σ" => D.toSecondKindInvolution.rationalInvolution

/-- Regularity of a rational point is separability of its reduced characteristic
polynomial over the CM field. -/
def IsRegularRational (γ : (σ).similitudes) : Prop :=
  letI := D.finite
  letI := D.central
  letI := D.simple
  (Langlands.CentralSimple.reducedCharpoly K A ((σ).underlyingUnit γ : A)).Separable

section Triples

variable {D} {p : ℕ} [Fact p.Prime]
  {c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n}
  {θ : ℂ →+* PadicAlgCl p} {nfun : (K →+* ℂ) → ℕ} {j : ℕ}

local instance (M : PadicField.{u} p) : CharZero M.Carrier :=
  Algebra.charZero_of_charZero (Padic p) M.Carrier

/-- The elliptic triple classes whose rational component is regular.
Separability is independent of the representative of the class. -/
def frobeniusRegularEllipticClasses (T : TestDatum.{0, 0, 0, u} c θ nfun j) :=
  {t : frobeniusEllipticClasses T // IsRegularRational D t.out.val.rational}

end Triples

section Support

variable [Module.Finite ℚ A] {p : ℕ} [Fact p.Prime] (q₀ : ℕ) [Fact q₀.Prime]

/-- Nonzero values of the away test have a regular component at the indicated place. -/
def HasRegularAwaySupportAt (hq : q₀ ≠ p)
    (cq : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace q₀) n)
    (w : FinitePlacesAbove K (rationalPrimePlace q₀))
    (f : (σ).PrimeToPoints p → ℂ) : Prop :=
  let v : PrimeToFinitePlace p := ⟨rationalPrimePlace q₀, by
    intro hp
    have hv := eq_rationalPrimePlace p hp
    exact hq (congrArg Subtype.val (Rat.HeightOneSpectrum.primesEquiv.symm.injective hv))⟩
  ∀ x, f x ≠ 0 →
    KottwitzLocal.IsRegularAtPlace cq w (DefiniteForms.primeToLocalMap σ p v x)

/-- Nonzero values of the finite adelic test have a regular component at the indicated place. -/
def HasRegularFiniteSupportAt
    (cq : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace q₀) n)
    (w : FinitePlacesAbove K (rationalPrimePlace q₀))
    (φ : (σ).FiniteAdelicPoints → ℂ) : Prop :=
  ∀ x, φ x ≠ 0 →
    KottwitzLocal.IsRegularAtPlace cq w ((σ).finiteLocalMap (rationalPrimePlace q₀) x)

end Support

end Langlands.Shimura.PEL.KottwitzPointCount

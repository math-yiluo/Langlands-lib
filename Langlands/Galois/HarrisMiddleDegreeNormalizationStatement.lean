import Langlands.Galois.HarrisEvenGeometricMultiplicityStatement

/-!
# The arithmetic normalization of a middle-degree multiplicity space

The last step of the geometric endpoint `HarrisEvenGeometricMultiplicityStatement` of
Harris's Theorem 1.2 with multiplicity: a continuous `λ`-adic representation `W` whose
Euler polynomial at almost every place `w` is the reverse of `P_w^a`, for a polynomial
`P_w` with coefficients in the number field `K` whose roots are, through `j : K → ℂ`, the
Satake parameters of a cuspidal class multiplied by `q_w^{(n-1)/2} μ_w(ϖ_w)` for an
algebraic Hecke character `μ`, gives a representation over `ℚ̄_ℓ` in Clozel's arithmetic
normalization with multiplicity `a`. The declarations are:

* `GaloisCoefficientExtensionStatement`: extension of scalars of a continuous Galois
  representation along a continuous ring homomorphism of coefficient fields, which maps
  Euler polynomials;
* `HarrisMiddleDegreeNormalizationStatement`: the normalization;
* `HarrisMiddleDegreeNormalizationReductionStatement`: the coefficient extension implies
  the normalization (with the adic avatars of algebraic Hecke characters, which the
  theorem `algebraicHeckeCharacterAvatar` provides).

None of them is proved here. See `HarrisMiddleDegreeNormalizationStatement.md`.
-/

noncomputable section

universe uK uL uM uV uW uA

namespace Langlands.GaloisRepresentation

open Polynomial Langlands.Global Langlands.Unramified Langlands.Automorphic
open NumberField (IsCMField)
open scoped Valued

/-- **Extension of the coefficients of a Galois representation.** For a continuous
ring homomorphism `f : L → M` of topological fields, every continuous finite-dimensional
representation `A` of `Gal(K̄/K)` over `L` (`K` a number field) has a continuous
representation `B` over `M` of the same dimension whose Euler polynomial at every finite
place where `A` has Euler polynomial `P` is the image of `P` under `f`. The representation
`M ⊗_L A` is such a `B`; up to isomorphism it can be carried by `M^d`, so its carrier
may lie in any universe containing that of `M`. The statement is not proved here. -/
def GaloisCoefficientExtensionStatement : Prop :=
  ∀ (K : Type uK) [Field K] [NumberField K]
    (L : Type uL) [Field L] [TopologicalSpace L] [IsTopologicalRing L]
    (M : Type uM) [Field M] [TopologicalSpace M] [IsTopologicalRing M]
    (f : L →+* M), Continuous f →
    ∀ A : Objects.{uK, uL, uV} K L,
      ∃ B : Objects.{uK, uM, max uM uW} K M,
        B.val.rank = A.val.rank ∧
          ∀ (v : FinitePlace K) (P : L[X]),
            HasEulerPolynomialAt A v P → HasEulerPolynomialAt B v (P.map f)

/-- **The arithmetic normalization of a middle-degree multiplicity space.** Let `E` be a
CM field, `c` a cuspidal class of `GL_{r+1}` over `E` with an attached spectrum `s`,
`K` a number field with `j : K → ℂ`, `μ` an algebraic Hecke character of `E`, `ℓ` a
prime with `ιℓ : ℂ ≅ ℚ̄_ℓ`, and `λ` a finite place of `K` with a continuous ring
homomorphism `f : K_λ → ℚ̄_ℓ` extending `ιℓ ∘ j`. Let `W` be a continuous representation
of `Gal(Ē/E)` over `K_λ` and `a > 0`. Suppose that at all but finitely many finite places
`w` of `E` outside the exceptional set of `s` there is `P ∈ K[X]` such that, for every
uniformizer `ϖ` of `E_w`, the roots of `j(P)` are the eigenvalues `tᵢ` of `s` at `w`
multiplied by `q_w^{r/2} μ_w(ϖ)`, and `W` is unramified at `w` with Euler polynomial
the reverse of `P^a` (mapped to `K_λ`). Then there is a continuous representation `R` of
`Gal(Ē/E)` over `ℚ̄_ℓ` of dimension `a (r + 1)` associated with `c` in Clozel's arithmetic
normalization with multiplicity `a` through `ιℓ` (`IsClozelAssociatedAt`). The statement
is not proved here. -/
def HarrisMiddleDegreeNormalizationStatement : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] [CompactSpace (AdeleQuotient E)]
    (r : ℕ) (c : CuspidalOperatorRealization.IsoClass E r)
    (s : SpectralSystem (FinitePlace E) (r + 1)),
    CuspidalOperatorRealization.IsoClass.HasSpectralSystem.{0, uW} c s →
    ∀ (K : Type) [Field K] [NumberField K] (j : K →+* ℂ) (μ : HeckeCharacter E),
      Harris.IsAlgebraic μ →
      ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ιℓ : ℂ ≃+* PadicAlgCl ℓ) (lam : FinitePlace K)
        (f : FiniteCompletion K lam →+* PadicAlgCl ℓ), Continuous f →
        (∀ x : K, f (NumberField.FinitePlace.embedding lam x) = ιℓ (j x)) →
        ∀ (a : ℕ) (W : Objects.{0, 0, uA} E (FiniteCompletion K lam)), 0 < a →
          (∀ᶠ w : FinitePlace E in Filter.cofinite, ∀ hw : w ∉ s.exceptional,
            ∃ P : K[X],
              (∀ ϖ : (FiniteCompletion E w)ˣ,
                Valued.v (ϖ : FiniteCompletion E w) = WithZero.exp (-1 : ℤ) →
                  (P.map j).roots =
                    (s.eigenvalues w hw : Multiset ℂˣ).map fun t =>
                      ((((residueCardinality w : ℝ) ^ ((r : ℝ) / 2) : ℝ) : ℂ) *
                        (μ.finiteComponent w ϖ : ℂ) * (t : ℂ))) ∧
              HasEulerPolynomialAt W w
                (((P ^ a).map (algebraMap K (FiniteCompletion K lam))).reverse)) →
          ∃ R : Objects.{0, 0, uV} E (PadicAlgCl ℓ),
            R.val.rank = a * (r + 1) ∧
              CuspidalOperatorRealization.IsoClass.IsClozelAssociatedAt.{0, 0, uV, uW}
                c ιℓ.toRingHom R a

/-- The extension of coefficients gives the arithmetic normalization: extend the
coefficients of `W` to `ℚ̄_ℓ` along `f` and twist by the inverse of a `ℚ̄_ℓ`-valued adic
avatar of `μ` (obtained from `algebraicHeckeCharacterAvatar`). -/
def HarrisMiddleDegreeNormalizationReductionStatement : Prop :=
  GaloisCoefficientExtensionStatement.{0, 0, 0, uA, uV} →
    HarrisMiddleDegreeNormalizationStatement.{uV, uW, uA}

/-- The two ring homomorphisms from `K` to its completion agree. -/
example (K : Type) [Field K] [NumberField K] (lam : FinitePlace K) (x : K) :
    NumberField.FinitePlace.embedding lam x = algebraMap K (FiniteCompletion K lam) x := rfl

end Langlands.GaloisRepresentation

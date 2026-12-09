import Langlands.Galois.HarrisMiddleDegreeNormalizationStatement

noncomputable section

universe uV uW uA

namespace Langlands.GaloisRepresentation

open Polynomial Langlands.Global Langlands.Unramified Langlands.Automorphic
open NumberField (IsCMField)
open scoped Valued

/-- **The arithmetic normalization of a representation over `ℚ̄_ℓ`.** Let `E` be a CM field,
`c` a cuspidal class of `GL_{r+1}` over `E` with an attached spectrum `s`, `K` a number field
with `j : K → ℂ`, `μ` an algebraic Hecke character of `E`, `ℓ` a prime with `ιℓ : ℂ ≅ ℚ̄_ℓ`.
Let `W` be a continuous representation of `Gal(Ē/E)` over `ℚ̄_ℓ` and `a > 0`. Suppose that at
all but finitely many finite places `w` of `E` outside the exceptional set of `s` there is
`P ∈ K[X]` such that, for every uniformizer `ϖ` of `E_w`, the roots of `j(P)` are the
eigenvalues `tᵢ` of `s` at `w` multiplied by `q_w^{r/2} μ_w(ϖ)`, and `W` is unramified at `w`
with Euler polynomial the reverse of `P^a` mapped to `ℚ̄_ℓ` by `ιℓ ∘ j`. Then there is a
continuous representation `R` of `Gal(Ē/E)` over `ℚ̄_ℓ` of dimension `a (r + 1)` associated
with `c` in Clozel's arithmetic normalization with multiplicity `a` through `ιℓ`. This is
the twist in `HarrisMiddleDegreeNormalizationStatement` applied over `ℚ̄_ℓ` using the
inverse of the `ℚ̄_ℓ`-valued avatar of `μ` (Clozel 1991, printed pp. 141–144). -/
def HarrisAlgebraicClosureNormalizationStatement : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] [CompactSpace (AdeleQuotient E)]
    (r : ℕ) (c : CuspidalOperatorRealization.IsoClass E r)
    (s : SpectralSystem (FinitePlace E) (r + 1)),
    CuspidalOperatorRealization.IsoClass.HasSpectralSystem.{0, uW} c s →
    ∀ (K : Type) [Field K] [NumberField K] (j : K →+* ℂ) (μ : HeckeCharacter E),
      Harris.IsAlgebraic μ →
      ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ιℓ : ℂ ≃+* PadicAlgCl ℓ)
        (a : ℕ) (W : Objects.{0, 0, uA} E (PadicAlgCl ℓ)), 0 < a →
          (∀ᶠ w : FinitePlace E in Filter.cofinite, ∀ hw : w ∉ s.exceptional,
            ∃ P : K[X],
              (∀ ϖ : (FiniteCompletion E w)ˣ,
                Valued.v (ϖ : FiniteCompletion E w) = WithZero.exp (-1 : ℤ) →
                  (P.map j).roots =
                    (s.eigenvalues w hw : Multiset ℂˣ).map fun t =>
                      ((((residueCardinality w : ℝ) ^ ((r : ℝ) / 2) : ℝ) : ℂ) *
                        (μ.finiteComponent w ϖ : ℂ) * (t : ℂ))) ∧
              HasEulerPolynomialAt W w
                (((P ^ a).map (ιℓ.toRingHom.comp j)).reverse)) →
          ∃ R : Objects.{0, 0, uV} E (PadicAlgCl ℓ),
            R.val.rank = a * (r + 1) ∧
              CuspidalOperatorRealization.IsoClass.IsClozelAssociatedAt.{0, 0, uV, uW}
                c ιℓ.toRingHom R a

end Langlands.GaloisRepresentation

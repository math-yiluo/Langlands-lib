# Polynomial infinitesimal characters along lines of basic representations

Module `Langlands.Representation.RealReductive.Bridge.BasicLineInfinitesimalCharacterProof`.

For a linear real reductive group `R` of inner type, this module proves
`BasicLinePolynomialInfinitesimalCharacter R` from the infinitesimal character of normalized
induction (`InducedInfinitesimalCharacterStatement`, Knapp 1986, Proposition 8.22), the
existence of Harish-Chandra parameters (`HarishChandraParameterExistenceStatement`, Knapp 1986,
Proposition 8.21), and a Cartan subalgebra and infinitesimal character for the inducing data.

## Results

- `LinearMap.eq_of_eq_on_complexifiedSubalgebra H e f g h`: two complex linear forms on the
  complexification `ℂ ⊗ H` of a real Lie subalgebra `H` (as the range of
  `baseChangeHom H.incl`) agree if they agree on the elements `1 ⊗ e m`, where `e : M ≃ H` is a
  real linear equivalence. Proof: surjectivity of the range restriction and induction on
  tensors.
- `BasicDataInfinitesimalCharacterData R : Prop`: for all basic data `(P, δ, ν₀)`, the Lie
  algebra of `M = P.zeroLevi` has a θ-stable Cartan subalgebra (`IsThetaStableCartan`), and the
  Harish-Chandra space of `δ` has an infinitesimal character. The module
  `Langlands.Representation.RealReductive.Bridge.BasicDataInfinitesimalCharacterExistence`
  proves it (`basicDataInfinitesimalCharacterData`).
- `basicLinePolynomialInfinitesimalCharacter_of_induced R hR hS55 hHC hδ`: if `R` is of inner
  type, then `InducedInfinitesimalCharacterStatement`,
  `HarishChandraParameterExistenceStatement` and `BasicDataInfinitesimalCharacterData R` imply
  `BasicLinePolynomialInfinitesimalCharacter R`.

## Proof of the last result

Let `(P, δ, ν₀)` be basic data and `α ≠ 0`. Take the θ-stable Cartan subalgebra `T` of the Lie
algebra of `M` and the infinitesimal character `χσ` of `δ`. `InducedInfinitesimalCharacterStatement`
gives a Cartan subalgebra `H` of `𝔤` with a real linear equivalence
`e : 𝔞 × T ≃ H` (`𝔞 = P.splitPart`), split Cartan subalgebras `ℂ ⊗ T` and `ℂ ⊗ H`, and, for a
Harish-Chandra parameter `Λσ` of `χσ` (from `HarishChandraParameterExistenceStatement`):

- for every `ν`, a linear form `Λ` on `ℂ ⊗ H` that agrees with `Λσ + ν` on the elements
  `1 ⊗ e(a, t)`, and an infinitesimal character `χ` of `π_{δ,ν}` with Harish-Chandra parameter
  `Λ`;
- two forms have Harish-Chandra parameters of the same infinitesimal character exactly when they
  are conjugate under the absolute Weyl group;
- for each `Λ`, the set of `ν` for which some Weyl conjugate of `Λ` agrees with `Λσ + ν` is
  finite.

Let `Λ₀` and `Λ₁'` be the forms given at `ν₀` and `ν₀ + α`. The forms
`Λ_s = Λ₀ + s (Λ₁' - Λ₀)` agree with `Λσ + ν₀ + s α`, so by the first result `Λ_s` is the form
given at `ν₀ + s α`; hence `π_{δ, ν₀ + s α}` has an infinitesimal character `χ_s` with
Harish-Chandra parameter `Λ_s`. By `exists_polynomial_isHarishChandraParameter` (module
`Langlands.Representation.RealReductive.Bridge.HarishChandraParameterLine`) every central `z`
has a polynomial `p_z` with `χ_s(z) = p_z(s)`. If some `p_z` has positive degree, it is the
required polynomial. Otherwise all `p_z` are constant, so `χ_s = χ_0` for every `s`; by the
Weyl-orbit clause each `ν₀ + s α` lies in the finite set attached to `Λ₀`, while
`s ↦ ν₀ + s α` is injective because `α ≠ 0`, a contradiction.

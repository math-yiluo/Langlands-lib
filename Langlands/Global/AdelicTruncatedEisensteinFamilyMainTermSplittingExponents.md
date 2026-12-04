# Exponents of cross pairs of constant terms

The module `Langlands.Global.AdelicTruncatedEisensteinFamilyMainTermSplittingExponents` proves
elementary facts about the exponents that appear in Lapid's formula (11) for pairs of
constant terms. They are used to pass from the exponents of the two constant terms
`E(λ)_Q` and `E'(λ')_Q` separately to the exponents of their cross pairs, as in E. Lapid,
*On Arthur's asymptotic inner product formula of truncated Eisenstein series*, Clay Math.
Proc. 13 (2011), §6, Corollary 2 (printed p.323), and §7 (printed pp.323–324).

## Conjugation and the half-sum of positive roots

Let `P` be a group scheme over `F`, `ComplexCharacterParameter F P = ℂ ⊗_ℤ X^*(P)` and
`RealCharacterDual F P = Hom(X^*(P), ℝ)`. Write `⟨λ, H⟩` for
`complexParameterPairing F P λ H` and `λ̄` for `parameterConj F P λ`, which conjugates the
complex tensor factor.

- `complexParameterPairing_parameterConj`: `⟨λ̄, H⟩ = conj ⟨λ, H⟩`. The proof is by
  induction on tensors; on a pure tensor `s ⊗ χ` both sides are `conj(s) · H(χ)`.
- `parameterConj_halfModulusParameter`: `ρ̄_P = ρ_P` for `ρ_P = halfModulusParameter F P
  = (1/2) ⊗ δ_P`, since `1/2` is real.
- `complexParameterPairing_halfModulusParameter_im`: `Im ⟨ρ_P, H⟩ = 0`, from the two
  preceding facts.

For complex parameters `x, y` of `P` and real `H`:

- `complexParameterPairing_pairExponent_re`:
  `Re⟨x + ȳ − 2ρ_P, H⟩ = Re⟨x + ρ̄_P − 2ρ_P, H⟩ + Re⟨y + ρ̄_P − 2ρ_P, H⟩`;
- `complexParameterPairing_pairExponent_im`:
  `Im⟨x + ȳ − 2ρ_P, H⟩ = Im⟨x + ρ̄_P − 2ρ_P, H⟩ − Im⟨y + ρ̄_P − 2ρ_P, H⟩`.

Since `ρ̄_P = ρ_P`, the right-hand sides involve the one-sided exponents `⟨x − ρ_P, H⟩` and
`⟨y − ρ_P, H⟩`. Both proofs expand the pairing linearly, use
`complexParameterPairing_parameterConj`, and for the imaginary part
`complexParameterPairing_halfModulusParameter_im`.

## Exponents of truncated inner products

For a standard index `S` of the canonical family
`StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν` and labels `ν₁, ν₂` at `P_S`,
the Library's `truncatedInnerProductExponent F i ν hG hi hν D S ν₁ ν₂` sends `X ∈ V T` to
`⟨ν₁ + ν̄₂ − 2ρ_S, (X − X_G)_S⟩`, where `X_G` is
`ArthurRelative.levelProjection hG hi ν D (simpleRelativeRoots i ν) X` and `(·)_S` is
`ArthurParabolicSpaces.toCharacterDual F i ν S.1`.

- `truncatedInnerProductExponent_re_eq_add`: the real part of the exponent of the pair
  `(ν₁, ν₂)` at `X` is the sum of the real parts of the exponents of `(ν₁, ρ_S)` and
  `(ν₂, ρ_S)` at `X`.
- `truncatedInnerProductExponent_im_eq_sub`: its imaginary part is the difference of their
  imaginary parts.

The exponent of `(ν, ρ_S)` is `⟨ν − ρ_S, (X − X_G)_S⟩`, the exponent of one constant term
with unnormalized label `ν` in Lapid's normalization. Both theorems apply the
corresponding pairing identity to `H = (X − X_G)_S`; the definition of
`truncatedInnerProductExponent` unfolds to that pairing.

## The negative cone of simple roots

Let `Δ_0 = simpleFinset ν hG hi` be the simple relative roots and `eval T α : V T →ₗ[ℝ] ℝ`
the evaluation of a character. For coefficients `y : X^*(T) → ℝ` with `y α ≤ 0` for all `α`,
the form `∑_{α ∈ Δ_0} y α • eval T α` lies in the closed cone spanned by the negatives of the
simple roots.

- `simpleRootNegativeCone_eval_nu`: such a form is `≤ 0` at `1 ⊗ ν`, and if it vanishes
  there, it is the zero form. Each simple root is positive for the generic cocharacter `ν`
  (`simpleRelativeRoots_subset_positive`), so `eval T α (1 ⊗ ν) > 0`. Every summand is
  then `≤ 0`, and a vanishing sum forces every coefficient on `Δ_0` to vanish.
- `simpleRootNegativeCone_add_ne_zero`: if two such forms are given and the second is
  nonzero, their sum is nonzero. In other words, the closed negative cone contains no line.
  The proof evaluates at `1 ⊗ ν` and applies the preceding lemma.
- `simpleRootNegativeCone_add`: the sum of two such forms is the form of the summed
  coefficients.

Together with the real-part identity, these show that the real parts of the cross-pair
exponents lie in the closed negative cone. If one of the two one-sided real parts is nonzero,
the real part of the cross-pair exponent is nonzero. This is the form in which Lapid uses
Corollary 2 on printed p.324.

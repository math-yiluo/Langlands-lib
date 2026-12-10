# Admissibility, Speh quotients and unitarizability of Speh blocks

Let δ be a representation of GL_n(F) and k a natural number. A Speh block
for (δ, k) (`IsSpehBlock F ψ ν hn δ k V`) is a representation V of
GL_{(k+1)n}(F) isomorphic to the image of a value A of the normalized
longest operator N(w₀, ·, ·) on

  δ[k/2] × δ[k/2 − 1] × ⋯ × δ[−k/2],

the induced representation with k + 1 copies of δ and real exponents
k/2 − j (j = 0, …, k). This module proves three properties of Speh blocks.
It also shows that a block-pair L-polynomial forces both representations to
be irreducible.

## Sources

- Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4)
  22 (1989), §I.2 (1), printed p. 609: if Re(s₁) ≥ ⋯ ≥ Re(s_r), the
  Langlands quotient L(δ₁[s₁], …, δ_r[s_r]) is the unique irreducible
  quotient of δ₁[s₁] × ⋯ × δ_r[s_r], and it is the image of the normalized
  operator N(w, δ, s) for the longest element w. This is the context of the
  definition of a Speh block as the image of the longest operator.
- The same paper, §I.5, printed p. 612, defines J(δ, a, b) as the irreducible
  quotient of δ[b] × ⋯ × δ[a]. Its statement (1) is that the centred module
  J(δ, a, b)[−(a + b)/2] is unitary (Speh). For a = −k/2 and b = k/2 this
  is the representation of `IsSpehBlock.isSpeh` and `IsSpehBlock.isUnitarizable`.
- Tadić, *Classification of unitary representations in irreducible
  representations of general linear group (non-archimedean case)*,
  Ann. Sci. ÉNS (4) 19 (1986), Appendix, Theorem A.8 (printed pp. 375–377):
  for a square-integrable δ in characteristic zero, the Speh representation
  is unitarizable. The Library proves this as
  `Classification.spehUnitarizability`, which `IsSpehBlock.isUnitarizable`
  applies.

The other deductions here are Library facts: the image factorization
`exists_imageFactorization`, the admissibility of induced representations
`induced_isAdmissible`, and the definition of the block-pair polynomial
`IsBlockPairLPolynomial`.

## Declarations

- `spehBlockDatum hn δ k` is the Speh datum (δ, k + 1)
  (`Classification.SpehDatum`) of rank n and length k + 1. Its degree is
  (k + 1)n.
- `IsSpehBlock.isAdmissible`: if δ is admissible, every Speh block for
  (δ, k) is admissible.
- `IsSpehBlock.isSpeh`: suppose δ is irreducible, unitarizable and square
  integrable, and V is an irreducible Speh block for (δ, k). Then V is the
  Speh representation u(δ, k + 1) in the sense of
  `Classification.SpehDatum.IsSpeh`. That is, δ is a discrete series, V is
  an irreducible quotient of the centred induced representation
  δ[k/2] × ⋯ × δ[−k/2], and every irreducible quotient of that
  representation is isomorphic to V.
- `IsSpehBlock.isUnitarizable`: under the same hypotheses, V is
  unitarizable.
- `IsBlockPairLPolynomial.isIrreducible`: if `IsBlockPairLPolynomial ρ ρ' L`
  holds, then ρ and ρ' are both irreducible.

## Proofs

- Admissibility. `exists_imageFactorization` factors the value A through
  its image. This gives an injective intertwining map from V to the target
  of A, which is an induced representation of admissible blocks. That
  target is admissible by `induced_isAdmissible`, and V is admissible by
  `isAdmissible_of_injective`.
- Speh quotient. The same factorization gives a surjection q from the
  source of A onto V. The centred induced representation
  `d.centeredInduced` of the datum d = `spehBlockDatum hn δ k` is that
  source: `twistedProductInduced_eq_induced_real` identifies real twisting
  with the complex-parameter model, and the exponent
  ((k + 1) − 1)/2 − j equals k/2 − j. So V, being irreducible, is an
  irreducible quotient of `d.centeredInduced`. The uniqueness clause comes
  from the Library's `Classification.squareIntegrableLanglandsQuotientUniqueness`,
  applied to the square-integrable Langlands datum
  `d.squareIntegrableLanglandsDatum` of the discrete series δ.
- Unitarizability. This is Tadić's unitarizability of Speh representations,
  `Classification.spehUnitarizability`, applied to `IsSpehBlock.isSpeh`.
- Irreducibility from an L-polynomial. When one rank is zero, the relation
  is `False`. When both ranks are positive, it is
  `RankinSelberg.IsLanglandsPairLPolynomial`. That relation presents each
  representation as the Langlands quotient of a tempered Langlands datum
  (`TemperedLanglandsDatum.IsLanglandsQuotient`), and such a quotient is
  irreducible by definition.

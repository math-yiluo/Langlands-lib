# Nonunitary exponents of the proper-source Bruhat summands

`Langlands.Global.eisensteinProperSourceBruhatExponent` proves
`Langlands.Global.EisensteinProperSourceBruhatExponentStatement`, with the statement's
quantifiers, hypotheses and conclusion unchanged.

## Statement proved

Let `F` be a number field and `G` a group scheme over `F` whose structure morphism is affine
and locally of finite type, with affine total space and a standard parabolic family `fam`. Let `I` and `J` be standard indices and `b` the standard
Bruhat constant-term data of `(P_I, P_J)`. Let `K` be a maximal compact subgroup of `G(𝔸)`
that is an Iwasawa compact for `P_I` and for the minimal parabolic `P_∅`, and whose preimage
in every standard Levi `M_L(𝔸)` is maximal compact. Let `rho` be a closed matrix representation
of `G` of size `N`, `G` smooth of relative dimension `d`, and `φ` a square-integrable inducing
form on `P_I` for `K`, `rho` and the differential commutator of `G`. Let `P_I → G` be a
closed immersion and `r` a root presentation of `P_I` with a monomorphic torus inclusion, a
finite relative Weyl group and a monomorphic torus factor, and let `A_I` and the torus of `r`
be split.

Then there is a radius `R` such that, on the `R`-regular parameters `λ` of `r`, the sum of the
Bruhat summands `b.summand hKmin w φ λ` over the minimal Weyl elements `w` with source index
`b.sourceIndex w ≠ I` satisfies `HasNonunitaryAffineExponentExpansion J`. That is, there are
finitely many linear maps `L i` from parameters of `P_I` to parameters of `P_J`, offsets `c i`
and degrees `k i` such that

* every `L i` sends imaginary parameters to parameters with zero real part,
* every `c i` has nonzero real part, and
* at every `R`-regular `λ` the sum is a sum of functions `e i` with polynomial orbit of degree
  at most `k i` and character `L i λ + c i + ρ_J` under the positive split component of `P_J`.

This is Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*
(2011), (13) and Lemma 6, printed pp. 321–323: the summands with proper source intersection
have exponents `[w(λ + μ)]_J`, and `Re [wμ]_J ≠ 0` for them.

## Proof

The theorem applies `eisensteinProperSourceBruhatExponentReduction`, which proves
`EisensteinProperSourceBruhatExponentReductionStatement`
(module `Langlands.Global.AdelicEisensteinProperSourceBruhatExponentReduction`), to its two
premises:

1. `automorphicExponentDecomposition.{0}` proves `AutomorphicExponentDecompositionStatement.{0}`.
   An automorphic function on `U_J(𝔸) M_J(F) \ G(𝔸)` is a finite sum of automorphic functions
   with polynomial orbits under the positive split component (module
   `Langlands.Global.AdelicAutomorphicExponentDecompositionProof`).
2. `squareIntegrableConstantTermExponentSigns` proves
   `SquareIntegrableConstantTermExponentSignsStatement`. For a square-integrable inducing
   form `φ` on `P_I` and `P_{I₁} ⊊ P_I`, every nonzero component of a normalized exponent
   decomposition of the constant term `φ_{P_{I₁}}` has strictly negative coefficients on the
   simple roots of `M_I` omitted by `M_{I₁}`, after restriction to the split component of
   `P_{I₁}` (module `Langlands.Global.AdelicSquareIntegrableConstantTermExponentSignsProof`).

The reduction module documents the argument. Every proper-source summand is expanded through
the exponent decomposition of `φ_{P_w}`, which gives the labels `[w(λ + ν − ρ_{P_w})]_J`.
Their linear parts preserve imaginary parameters. The strict source signs are transported by
`w` with `bruhatStrictRootCoefficient` and paired with an integral lift of the standard
cocharacter of `P_J` (`parameterRealPart_bruhatOffset_ne_zero`), so the offsets have nonzero
real part. Lapid's proof of Lemma 6 obtains the source signs from Mœglin–Waldspurger I.4.11
and argues with fundamental coweights; the Lean route uses the standard cocharacter of `P_J`
instead.

## Source

- E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*,
  Clay Math. Proc. 13 (2011), (12), (13), Lemma 6 and its proof, printed pp. 322–323.
  `lapid-2011-asymptotic-inner-product-truncated-eisenstein`.

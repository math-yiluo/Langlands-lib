# Polynomial annihilation by the Harris sum of squares

`harrisEnvelopingSquare` is the square in the complex enveloping
algebra of a real Lie element, and `smoothHarrisSquareSum` is the action
on smooth adelic functions of the sum of these squares over a finite
family. By `smoothHarrisSquareSum_eq` it is the sum of the squares of
the real right derivatives.

Here `K∞` is the full archimedean stabilizer
`D.archimedeanCentralizer C`, the centralizer of the Shimura
homomorphism (Kottwitz 1992, §1; Harris–Taylor 2001, III.1). It is
compact only modulo the centre and contains the positive real scalars.
A vector is `K∞`-finite when the span of its right `K∞`-translates is
finite-dimensional.

A derivative in `Lie(K∞)` preserves the finite-dimensional span of the
right `K∞`-translates of a `K∞`-finite smooth vector. The curve
`t ↦ f(· exp(tX))` stays in this span, and a derivative of a curve in a
finite-dimensional subspace of the function space stays in that
subspace.

## Statement

`exists_monic_aeval_smoothHarrisSquareSum` takes a finite family `X` of
real Lie elements, a subset `J` of indices with `X j ∈ Lie(K∞)` for
`j ∈ J`, and a smooth vector `f` that is both `K∞`-finite and finite
under the centre `Z(U(𝔤_ℂ))` of the enveloping algebra. It assumes, as a
premise, the signed centrality identity: the enveloping sum of all the
squares minus twice the `J`-sum lies in the centre. Under these
hypotheses the action of the full sum of squares has a monic polynomial
annihilating `f`.

## Proof

Twice the `J`-sum of squares preserves the span of the right
`K∞`-translates of `f`. Every vector of this span is centre-finite,
since right translation preserves the centre-finite submodule. Enlarge
the span by the action of the centre. The result is still
finite-dimensional, and it is stable under twice the `J`-sum, because
that element commutes with central elements.

By the centrality premise, the full sum of squares is a central element
plus twice the `J`-sum. Both summands preserve the enlarged space. The
minimal polynomial of the restricted endomorphism therefore annihilates
`f`.

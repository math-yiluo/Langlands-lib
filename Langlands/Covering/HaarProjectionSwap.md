# Exchanging the complementary parts of two Haar integrals

Let \(V\) be a locally compact, second countable abelian topological group with
its Borel σ-algebra, let \(\nu\) be a Haar measure on \(V\), and let
\(P : V \to V\) be a continuous additive map with \(P \circ P = P\). Every
\(Y \in V\) splits as \(Y = PY + (Y - PY)\), with \(PY\) in the image of \(P\)
and \(Y - PY\) in its kernel.

The theorem `integral_projection_mul_integral_projection_swap` states that for
arbitrary functions \(a, a', b, c : V \to \mathbb C\)
\[
\Bigl(\int a(PY)\, b(Y - PY)\, d\nu\Bigr)\Bigl(\int a'(PY)\, c(Y - PY)\, d\nu\Bigr)
= \Bigl(\int a(PY)\, c(Y - PY)\, d\nu\Bigr)\Bigl(\int a'(PY)\, b(Y - PY)\, d\nu\Bigr).
\]
The integrals are Bochner integrals, so the identity holds without any
integrability hypothesis, in the convention that a non-integrable integrand
has integral \(0\).

## Proof

The map `projectionSwap`
\[
(Y, Y') \mapsto \bigl(PY + (Y' - PY'),\; PY' + (Y - PY)\bigr)
\]
is a continuous additive automorphism of \(V \times V\). It keeps the image
parts and exchanges the kernel parts of the two coordinates, so it is an
involution (`projectionSwap_symm`).

`map_projectionSwap` shows that it preserves every Haar measure \(m\) on
\(V \times V\). Mathlib's Haar character `addEquivAddHaarChar` of an additive
topological automorphism is a positive real number. The character of the
inverse is the inverse of the character (`addEquivAddHaarChar_symm`), so the
character \(c\) of the involution satisfies \(c^2 = 1\), hence \(c = 1\). Then
`addEquivAddHaarChar_smul_map` gives that the image of \(m\) is \(m\).

For the theorem, Fubini's identity for products of functions of separate
variables (`integral_prod_mul`, which needs no integrability) writes each side
as one integral over \(V \times V\) for the product measure \(\nu \times \nu\),
which is a Haar measure. Changing variables along the swap, a measurable
embedding that preserves \(\nu \times \nu\), turns the integrand of the
right-hand side into that of the left-hand side. The images
\(P(PY + (Y' - PY')) = PY\) and the kernel parts \(Y' - PY'\) are computed with
\(P \circ P = P\).

## Typical use

For a space \(V\) of adelic coordinates and \(P\) the projection onto the
coordinates at a finite set of places, the identity exchanges the factors
outside that set between two integrals over \(V\).

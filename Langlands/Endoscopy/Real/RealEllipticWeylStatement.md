# Fixed Weyl classes and the transported elliptic invariant

Write \(T\) for the rotations in a complex chart \(E\) of sign \(s\), and \(M\)
for the exchange on the last pair. `FixedClass` asks that \(n\) normalize \(T\)
and satisfy \(Mn=n\,tM\) for some \(t\in T\). Thus the class of \(n\) modulo
\(T\) is fixed under conjugation by \(M\). We restrict \(n\) to the special
orthogonal group in `RealEllipticWeylStatement`.

For a `SignedOrder` \(w\), permute the first \(m\) pairs and interchange axes
as prescribed by its bits. Keep the last pair in place and swap its axes just
when the number of swaps on the other pairs is odd. Let \(N_w\) denote the
resulting `lift`. The module proves preservation of the cross form, commutation
with \(M\), and the rotation identity
\[
  N_w R(w^*a) = R(a) N_w.
\]
Here \(w^*\) is `pull`, which reads the multiplier at the target pair and
inverts it for a swap. In particular \(N_w\) is a normalizer with fixed class.

The statement asks for two facts. Each \(N_w\) has determinant one. Each
special normalizer with fixed class is \(N_w R(a)\) for a unique signed order
\(w\) and some complex torus point \(a\). This is the matrix version of fixed
Weyl representatives in Kaletha–Mezo, arXiv:2605.06922v1, §6.9, p. 72, in the
even orthogonal setting of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
arXiv:2410.13504v3, Appendix E.1. Compare Kaletha, arXiv:2210.02519v2,
Proposition D.0.3(8) for the fixed Weyl action on folded roots. In this model
one expects a normalizer to permute opposite weight lines in pairs, and the
fixed class condition to preserve the distinguished pair. The total number of
swaps must be even because the permutation of whole pairs has positive sign.

## Effect on the pairing

Let \(F\) be a second chart of sign \(t\) and \(C\) the change of chart from
\(E\) to \(F\) with the same marked axes. In the trivial ambient twist, for a
circle tuple \(u\) the module computes the representative associated with
\(C N_w R(a)\). Before the cocycle inversion convention it is
\[
  \big( (w^*t)/s,\ w^*u \big) \;/\; \partial a.
\]
On signs the pullback only permutes the planes. The calculation uses the
signed real structure in the two charts, hence it pulls back the target sign
before dividing by the source sign. It uses the **same** torus point \(a\)
in both entries of the coboundary. Passing to the class removes the coboundary
and the final circle coordinate. These identities hold for every displayed
lift product without the classification of normalizers.

For `P` satisfying `EllipticPairing.Normalized`, a parameter sign \(r\) and
nonnegative weights \(b\) with final weight zero, `pairing_lift` evaluates
`P` at the inverse normal class of `frequency r b` and the computed class as
\[
  \big(\operatorname{signLabel}((w^*t)/s,r)\,
       \operatorname{ellipticCharacter}_b(w^*u)\big)^{-1}.
\]
The sign representative is its own inverse. This formula is for the pairing
itself. The opposite-component identity uses its reciprocal.
`RealEllipticWeylStatement.evaluate` extends the calculation to each special
normalizer with fixed class assuming the statement. This isolates the torus
calculation suggested by the numerators of Kaletha–Mezo (6.9.5) and (6.10.3),
with the action written as pullback by the chosen representative. Identification
with the packet and transfer terms, a special change of marking when required,
and the determinants in the denominators are separate issues.

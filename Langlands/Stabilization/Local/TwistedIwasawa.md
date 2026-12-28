# The integration map for twisted induction

Fix a twisted source \(X\) over a nonarchimedean local field of
characteristic zero. Write \(\alpha\) for its rational automorphism.
`TwistedIwasawa.Statement` asserts that some positive power of
\(\alpha\) is conjugation by a rational point and that \(\alpha\)
preserves the specified Haar measure.

For any source Levi chart with twisted embedding \(j\) and any
evaluation point \(x\) of an induced section, the map
\[
  (m,u,k)\longmapsto x^{-1}j(m)\alpha(uk)
\]
pushes \(dm\,du\,dk\) to the ambient Haar measure \(dg\). These are
exactly the measures of `SourceRestriction` and `ParabolicChart`.
The chart need not have \(j(1)=1\). No invariance of the compact
subgroup under the twist is assumed.

This change of variables is derived for the normalized induction
action in Waldspurger, *La formule des traces locale tordue*,
arXiv 1205.1100v2, §2.5 (3), p. 37. It is used to write the integrated
action with \(x\gamma=j(m)\cdot(uk)\) in the twisted space.
The rational inner power strengthens the geometric finite outer order
in `Source` on rational points. The mechanism is to multiply all
distinct Galois conjugates of a geometric conjugating element. They
induce the same inner automorphism and hence commute with one another.
The product descends and conjugation by it acts by a positive power.

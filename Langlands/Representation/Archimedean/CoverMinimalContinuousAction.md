# Continuous compact action for a lifted minimal pair

Let \(p:\widetilde G\to G\) be a finite central cover of the group of a
minimal parabolic pair, and let \(V\) be a complex normed space.
The proper map \(p\) makes \(\widetilde K=p^{-1}(K)\) compact, so
\(C(\widetilde K,V)\) carries the supremum norm. Write \(B\) and \(H\)
for the compact and logarithmic split coordinates of the compact-first
Iwasawa decomposition. `coverMinimalCompactAction` gives a representation
on \(C(\widetilde K,V)\) by continuous linear operators with formula

\[
  (\pi_\nu(g) f)(k)
   = \exp\!\bigl(-(\nu+\rho)(H(g^{-1}k))\bigr)\,f(B(g^{-1}k)).
\]

The supremum of the modulus of the exponential on \(\widetilde K\)
bounds the operator norm. The identity and product laws follow from the
Iwasawa coordinate formulas. Right multiplication by a split and
unipotent factor keeps \(B\) fixed and adds the logarithmic split
coordinate. Consequently the formula defines an action on all
continuous compact functions. On \(\widetilde K\) it gives inverse left
pullback.

`continuous_coverMinimalCompactAction` proves joint continuity in the
parameter, group element and compact function. It uses continuity of
the coordinates and evaluation, followed by the compact-open
exponential law. If \(f\) is the restriction of a normalized smooth
induced section \(F\), the action has value \(F(g^{-1}k)\) at \(k\).
This agreement follows from the covariance formula for \(F\) with the
Levi element equal to the identity.

The construction uses the normalized covariance immediately above (7.2)
and the left action immediately below it in Knapp,
*Representation Theory of Semisimple Groups* (1986), Chapter VII, §1,
p. 168. The compact-picture action appears after (7.3a) on p. 169.

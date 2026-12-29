# Intersections in the central character quotient

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1 (2016), V.2.1, pp. 496–497, prove (6) by lifting a projected
element to a subspace satisfying both the orbital transfer condition
and stability. `CentralIntersectionStatement` gives the algebraic
intersection property underlying this step and the reduced support
representative on p. 497.

Use a rational chart with geometrically inner twist on a connected
reductive real group \(G\). Write \(N=d(H(\mathbb R))\) for its real
derived subgroup and \(C\) for a subgroup of the real points of the
centre. As in `DerivedSplittingStatement`, the explicit premises are
the Endoscopy convergence theorem `Transfer.Archimedean.OrbitalStatement`
and the Trace Formula theorem `RealAdjointFiberStatement` for every
twist and characteristic polynomial on \(H\).

Let \(W=D_{\rm geom}\) in the continuous dual of `realArchOrbital`,
using the measures of `SourceData`. The action on the dual is
\[
 (L(c)\delta)([f])=\delta([x\mapsto f(cx)]).
\]
For a character \(\chi:C\to\mathbb C^\times\), write \(R_M\) for
the span of \(L(c)\delta-\chi(c)\delta\) with \(\delta\in M\).
In II.1.10, p. 214, the superscript \(c\) on distributions denotes
\(L(c^{-1})\), since \(\delta^c(f^c)=\delta(f)\) and \(f^c(x)=f(cx)\).
Thus for auxiliary tests transforming by \(\lambda_\natural^{-1}\)
one takes \(\chi=\lambda_\natural^{-1}\) in this convention.

Let \(q\) denote the algebraic projection of the continuous dual
modulo \(R_W\). For subspaces \(M,B\subseteq W\) preserved by central
translations and by the normalized smooth invariant affine characters
of `ClosedUnderAffineCharacters`, the two identities are
\[
 M\cap R_W=R_M,\qquad q(M\cap B)=q(M)\cap q(B).
\]
The second is `ImageIntersection`. The first controls relations within
each subspace. Further, every \(\delta\in M\) is congruent modulo \(R_M\)
to an element of \(M\) supported on finitely many derived cosets with
pairwise distinct \(C\)-orbits, transforming under \(L\) by \(\chi\)
on \(\Delta=C\cap N\).

These assertions follow from the direct sum over derived cosets.
Translation permutes the cosets with finite stabilizer \(\Delta\).
Transport to a chosen representative of each orbit followed by
character averaging over \(\Delta\) gives a common choice of lifts for
the two subspaces. The quotient here is algebraic. Application to MW's
analytic projection requires identifying its kernel and its stable
image, as well as verifying the two invariances for the subspaces in
question.

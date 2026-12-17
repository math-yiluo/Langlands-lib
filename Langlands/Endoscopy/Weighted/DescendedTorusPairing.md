# The pairing on a descended torus

Let $A$ be the geometric points of the descended torus, $B$ the points of
its complex dual, and $S$ a subgroup of $B$ containing the Weil-fixed
points. The inclusion into the simply connected torus has image killed
by the differential of the geometric complex. `KernelTorusMap.classMap`
thus maps `torusClasses`, the complex $[A\to 1]$, into that complex. On
the dual side a quotient killing the image of the differential projects
to $[1\to B]$.

Given a homomorphism $\beta:S\to\operatorname{Hom}(H^1(F,A),\mathbb C^\times)$,
`ClassPairing.pairing` evaluates $\beta$ on the dual point and the locally
constant cocycle class extracted from the two representatives. Multiplying
representatives multiplies classes and points. A change of representative
on the left gives a cohomologous cocycle, and one on the right leaves the
dual point unchanged. This proves the pairing laws.

`ClassPairing.restrict` assumes the two maps of complexes are adjoint. It
applies adjointness to an arbitrary representative of a class and identifies
the [restricted character](TorusPairingCharacter.md) with $\beta(q(s))$,
where $s$ is the degree-one component of the Weil representative.

For an algebraic torus over a nonarchimedean local field, `descendedTate`
uses [local torus duality](../LocalDuality/TorusDuality.md) on the component
of a Galois-fixed dual point. `descendedTate_eq_iff` identifies its values
with `HasTorusValue`, the evaluation cup and local invariant description.
`tateClassPairing` and `descendedTate_restrict` give the resulting pairing
and the restriction formula. The comparison of Weil and Galois fixed points,
the dual projection and adjointness for the ambient pairing are inputs.

## Sign

Kottwitz–Shelstad, *Foundations of twisted endoscopy*, Appendix A,
(A.3.12) and (A.3.14), pp. 137–138, uses the positive Tate–Nakayama
pairing with the fixed dual point. In Mœglin–Waldspurger I.6.3, p. 160,
the **inverse** of the ambient pairing enters the absolute factor. The
[transport identity](PinnedTorus.md) multiplies the new geometric cycle by
the transporter cycle to recover the old one, so the variation uses the
positive restricted pairing.

Kottwitz, *Transfer factors for Lie algebras*, (5.1), p. 137, writes an
inverse pairing for the same class $[g^{-1}\sigma(g)]$ when $g$ takes the
base point to the new point. `descendedTate_inv` gives the precise conversion
by evaluating the inverse character at the inverse dual element. This is
the inversion of the standard endoscopic element described for $\Delta'_0$
in Kottwitz–Shelstad, *On splitting invariants and sign conventions in
endoscopic transfer*, §§5.4–5.5, pp. 14–16.

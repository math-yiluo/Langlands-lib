# Inverting the regular correspondence and its kernel identity

`nonstandardReversal` proves [the reversal statement](NonstandardReversal.md).
The construction uses the two rational maps, with their root and coroot
scales as in Waldspurger, *L’endoscopie tordue n’est pas si tordue,
intégrales orbitales* (15 May 2006), §1.7, pp. 13–14. Its effect on the
Lie measures of §3.10, p. 39, is proved directly from `CompatibleAt`.

`Reversal.inverseIsogeny` inverts both rational maps. Applying the inverse
map to each image of a line recovers its original generator up to span.
The transposition relation follows by substitution. `Reversal.inverse`
exchanges the chambers, inverts the bijection of roots and takes the
reciprocal scale at the corresponding root. Positivity makes cancellation
valid in both scaling laws. Applying the inverse to each equivariance
equation gives equivariance in the other direction.

To identify the map of Lie algebras on the **whole** pinned torus,
`inverse_lieMap` uses a cleared inverse map on characters. Write \(n\) for
the product of the two indices and \(g\) for the integral map realizing
\(n\) times the inverse pullback. Both the new Lie map and the inverse of
the old Lie map, evaluated on \(X\) and then on \(n x\), give \(X(g x)\).
Cancel \(n\), a unit in the splitting field. This includes central
directions that root evaluations need not detect.

For any two triples with inverse Lie maps, `corresponds` transports the
toral parameter and uses `TripleClassesProof.regular_iff`. For
`compatible`, interchange the conjugators. Apply their common direction
condition to the inverse image of the new input vector. This identifies
the inverse linear equivalence of centralizers. Its form identity follows
by substituting both inverse images. For a measure \(dV\) and an
equivalence \(e\), the new witness is \(e_*dV\). Linear extension to the
ambient tangent spaces proves continuity in both directions, hence the
pushforward is Haar. Pushing it back gives exactly \(dV\), so the two
exponential conditions hold for the original group measures.

Finally `comparison` writes a reversed parameter as the image of the
original one, exchanges the two finite transversals and applies symmetry
of equality to the two weighted sums. The correspondence at the second
pair is reversed by the same argument as at the first. Applying all three
implications in both directions gives `Reverses`. Exchanging the two
simple connectedness witnesses gives the assertion for `Triple`.

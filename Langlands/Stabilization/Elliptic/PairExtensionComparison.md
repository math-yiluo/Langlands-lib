# Comparing extensions over an ambient dual torus

`PairExtensionComparisonStatement` isolates the matrix comparison in the proof
of Kottwitz, *Stable trace formula: elliptic singular terms* (1986), Lemma 9.7,
pp. 396–397. It uses the extension formulation of an endoscopic datum in
`GaloisDatum` and the dual torus action `PairLift.act`.

Fix a dual model of a connected reductive group over a number field and a
maximal torus with dual embedding $j$. `PairLift.RealizesParameter` says that
a matrix $x$ in the ambient dual group conjugates the parameter of $D$ to
$j(u)$, that the conjugated extension contains the dual torus in its kernel,
and that for each $\sigma$ it contains a lift inducing the given action of
$\sigma$ on this torus. These are the properties furnished by an admissible
rational torus identification. The lifts are chosen individually.

Suppose the corresponding conditions hold for $E,y,v$, and $u$ and $v$
agree on the simply connected preimage torus. Then $y^{-1}x$ realizes an
equivalence from $D$ to $E$. In particular, it conjugates the full extension
of $D$ onto that of $E$ and carries the parameter to the other parameter up
to a central factor. The reason is that the central factor leaves the
connected centralizer unchanged, while any two lifts over the same $\sigma$
with the specified torus action differ by a point of the dual torus.

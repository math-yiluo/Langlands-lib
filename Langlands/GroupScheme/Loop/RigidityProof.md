# A frame determines an equivariant map

`Langlands.GroupScheme.Loop.rigidity` proves `RigidityStatement`. For an
affine group scheme over \(k[[t]]\) and any commutative \(k\)-algebra \(A\),
there is at most one equivariant isomorphism between two disc torsors
carrying the first frame to the second.

`Framed.ext_of_frame` proves uniqueness more generally for equivariant
maps from the framed torsor \(P\) to any scheme \(Y\) separated over the
disc \(D = \operatorname{Spec} A[[t]]\) and equipped with a left action of
the disc group.
Let \(j : U \to D\) be the puncture and \(s : U \to P\) the frame. On the
pullback \(W = U \times_D P\), with projections \(p\) and \(q\), simple
transitivity gives a group element \(a\) over \(W\) with
\(q = a \cdot (s \circ p)\). Equivariance therefore gives
\(f \circ q = g \circ q\) as soon as \(f \circ s = g \circ s\).

The injection \(A[[t]] \to A((t))\) makes \(j\) schematically dominant
by `puncture_dominant`, including for nonreduced \(A\). Since \(j\) is
quasi-compact and \(P \to D\) is flat, its pullback \(q\) is schematically
dominant too. Separatedness of \(Y \to D\) now gives \(f = g\) by
`ext_of_isSchemeTheoreticallyDominant`.

For `rigidity`, the group stays affine under base change to \(D\), so
`FppfTorsor.affine` gives affineness of the target torsor over \(D\) by
fppf descent. In particular it is separated over \(D\). Applying the lemma
to the underlying equivariant maps determines the isomorphisms themselves.

# Extending a stabilizer torsor

`OrbitPresentation.nonempty_of_twist` constructs the objects of the
induction functor in `OrbitGerbeStatement`, assuming the existence of
contracted products in `TwistedTorsorStatement`. This implements the
direction from stabilizer torsors to the orbit in Ngô, *Le lemme
fondamental pour les algèbres de Lie*, §2.2, Proposition 2.2.1.

An `OrbitPresentation` of \(Q\) consists of a quotient object \(A\)
and an equivariant frame map \(j:Q\to A.P\) universal among such maps.
Take the trivial left \(G\)-torsor and let \(H\) act by
\(h\cdot r=rk(h)^{-1}\). This commutes with left multiplication. Form
its twist by \(Q\). The orbit map \(r\mapsto r y\) is invariant under
\(H\) because \(k(H)\) fixes the section \(y\), so it descends to an
equivariant map on the twist. The map \(j\) sends \(t\) to the class
of \((t,1)\).

For a frame map \(i:Q\to B.P\), the formula
\((t,r)\mapsto r\cdot i(t)\) is invariant under the diagonal action
and equivariant for \(G\). It descends to a map of \(G\)-torsors,
which is invertible by `EquivariantMap.toHom`. The frame equation
ensures compatibility with the two maps to \(Z\). Uniqueness follows
by evaluating on the classes of pairs, since the class of \((t,r)\)
is the translate of \(j(t)\) by \(r\).

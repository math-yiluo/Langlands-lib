# The common label map on Levi orbits

`PairedOrbitStatement` descends the comparison in
[`ToralLabel`](ToralLabel.md) to the two quotients in
[`ToralOrbit`](ToralOrbit.md). It concerns the geometric Levi orbits
used in Waldspurger §7.1, before imposing the fixed point condition.
The joint comparison is derived by applying the reflection comparison
to the roots of the Levi pair in Halleck-Dubé §17.

Write \(K\) for the field of geometric toral coordinates, \(k\) for the
graded coefficient field and \(j_R\) for `toralTransport` over \(R\).
The two lattice indices and \(2\) must be units over both fields.
Take a common pinned action and a Levi pair with reflection subgroups
\(W_1,W_2\). The assertion gives **unique bijections** \(j,f\) on
the respective point and label orbit spaces satisfying
\[
 j([X])=[j_K X],\qquad
 f([(r_i,Z_i)_i])=[(r_i,j_k Z_i)_i].
\]
These formulas are `MapsToralOrbits` and `MapsLabelOrbits`. For every
point orbit \(o\) and label orbit \(z\) the graph relation
`HasOrbitLabel` holds at \((o,z)\) if and only if it holds at
\((j(o),f(z))\). In particular, for two filtered fields with the same
graded field and the same Levi pair, the specification of \(f\) is
identical. A common label for the two first orbits therefore gives a
common label for their two images. This comparison by itself does not
assert that every label can be lifted over both fields.

For a pinned automorphism acting by \(a\) on the character lattice,
`changePoint` sends \(X\) to \(s\circ X\circ a^{-1}\), where \(s\)
is any additive endomorphism of the values. `changeLabel` applies this
formula in each degree \(r\) with its own \(s_r\), preserving the
depth. For the two actions of any common pinned element and the same
changes of values, the two orbit maps intertwine these formulas on
representatives. Allowing a separate \(s_r\) accommodates the inertia
factor on the graded piece as well as the residue field action. The
formulas do not prescribe a choice of tame uniformizer roots or a sign
convention for that factor.

## Sources

* J.-L. Waldspurger, *Endoscopie et changement de caractéristique, intégrales orbitales pondérées*, §§6.1–2, pp. 1795–1796 and §7.1, pp. 1809–1811. `waldspurger-2009-changement-integrales-ponderees`, SHA-256 `583f1ed637c67f873e3d085b185cbc47efc7767b38c845a674df406e03e4ff51`.
* Halleck-Dubé, Definitions 17.1, 17.3–4 and Proposition 17.5, pp. 172–173. `halleck-dube-2611-26750-v1`, SHA-256 `c02813f2fa918d3256c7032d4e903f56e5612eaf16266b742e95334bff4b4aed`.

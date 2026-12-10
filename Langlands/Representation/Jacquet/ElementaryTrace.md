# Elementary traces on unnormalized Jacquet coinvariants

Let `K` be the compact open subgroup used in conjugation saturation. The
compact open `J` inside it has Iwahori factorization and contraction as in
`IsIwahoriContraction`, with the same Levi intersection as `K`. The
geometric conditions in `IsElementaryTraceLevel` identify the `J`-saturation
with the contracting double coset `J t J` and ensure its conjugates by
representatives for `J \ K` are disjoint. The same conditions with twisted
conjugation apply on the generator component. Strict Iwahori filtrations
give the double-coset identity by `doubleCoset_eq_twistedLeviSaturation`,
and Labesse's transporter lemma gives the transporter condition for his
positive parameters. When `J = K`, the transporter condition is automatic.

The elementary function is the indicator of the saturation divided by
`μ(K)` for ambient left Haar measure `μ`. The density is the inverse
Haar modulus of conjugation by `t` on `N`. Equivalently, it is the index
of the conjugate of `J ∩ N` by `t` in `J ∩ N`, the ratio of the volume
of `J t J` to `μ(J)`. In the root-space convention this is
\(q^{2\langle \tau,\rho\rangle}\), with the roots counted with their
multiplicities. This convention uses the unnormalized Jacquet action.

`ElementaryTraceStatement` gives the trace of that action at `t` on the
`K ∩ M`-fixed coinvariants. `TwistedElementaryTraceStatement` uses an
automorphism `σ` and an intertwiner `A` whose powers of order `l` are the
identity. The automorphism preserves the levels and the Levi and radical
subgroups. The intertwiner descends through the coinvariant quotient, and
the operator on Levi fixed vectors is the descended intertwiner followed
by the action of the parameter. Both statements include finite
dimensionality of the Levi fixed space.

J.-P. Labesse, *Fonctions élémentaires et lemme fondamental pour le changement
de base stable*, Duke Math. J. **61** (1990), §2, printed pp. 520–521 and §3,
Proposition 4 and its twisted analogue, printed pp. 522–523.
`labesse-1990-fonctions-elementaires`, SHA-256
`ed3c59b43f7e2c6f32efe820c599801ee196cd7c699626771216b5e8316eff5f`.
W. Casselman, *Characters and Jacquet modules*, Math. Ann. **230** (1977),
§§3–5, printed pp. 102–105, especially §5.1 and §5.2 on p. 104.
`casselman-1977-characters-and-jacquet-modules`, SHA-256
`281d6e9f98c1b161bb4b357646bdca21aa51dbf076ff4c4d17ecd112f3ccaa49`.

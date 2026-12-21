# Generic action after restriction of a signed Levi

AGIKMS, *Local intertwining relations and co-tempered A-packets of
classical groups*, §1.10 p. 30 and Appendix D.2 pp. 181–182, uses the
paired extension on the inducing space in the self-intertwiner. The
comparison in the proof of Lemma 6.3.1, pp. 106–107, uses the character
identity on product tests. `SignedGenericActionStatement` is an internal
conditional application of that method to a signed presentation and to
`FixesGeneric`. It separates the comparison on the inducing space from
the Whittaker equation of Theorem 1.8.1(1).

Take a nonempty list of GL blocks in the presentation, the specified
signed lifts with involutive twists, a word with Weyl image $w$ and
residual component $s$, and a representative $\epsilon$ satisfying
`ResidualComponent`. The hypotheses include `ProductIdentity` for this
word on the original operators, equality of pairings on equal residual
labels, a tempered residual parameter with trivial Arthur component and
ECR2 on the indicated smaller tempered parameters. The GL lines and
invariance under the twists are required at strictly smaller degrees.
`SignedResidualGeneric` supplies the residual Whittaker information,
including the detection condition in the outer case.

Write $H$ for the product of all GL factors with the connected residual
group. Identify the Levi of a parabolic $P$ with $H$ by $\alpha$, with
Haar measure pushed forward to the restriction of the actual product
measure. The action of the chosen lift $d$ on this Levi must correspond
to conjugation by the full lift followed by conjugation by $(1,\epsilon)$.
The Levi character on $U_0$ must realize the prescribed GL and residual
characters on the separate axes. Split each restricted full inducing
representation in these coordinates, tagging its summands by equivalent
admissible representations $\pi_c$. Every tag must occur.

The conclusion gives equivalences $E_c$ from $d\pi_c$ to $\pi_c$.
Every intertwiner from $\pi_c$ into any full restriction carries $E_c$
to `R.shifted`. For each full occurrence its twisted trace against the
extension by zero from $H$ is the sum of the corresponding connected
twisted traces, counted once per summand. Every inducing Whittaker
functional is fixed by $E_c$.

Finally suppose the open cell satisfies the stated closedness, embedding
and character kernel conditions. Wherever the induction has a nonzero
Whittaker functional, assume both induced lines have dimension one,
the indicated smoothness holds, and there are Jacquet values at zero
for the same nonzero inducing functional. The original induced value
must be nonzero and the two values must satisfy the Whittaker equation
for the given operator $T_c$. Then $d.\mathrm{selfMap}(\pi_c,T_c,E_c)$
fixes every generic summand of any of the specified splittings. This is
the action premise of `GenericCoefficientStatement`. The hypotheses do
not assert uniqueness across tags. The result does not construct the
coordinates, establish transfer of the product tests, or identify the
packet for Levi data outside the signed presentation.

# Scale of an induced orbital basis vector

The basis ratios of Arthur, *A stable trace formula. I. General expansions*,
§1, pp. 16–19, (1.4), and the adjoint pairing on pp. 22–23, (1.7),
motivate this consequence of the single-orbit measure comparison. It
concerns the actual integral defining a normalized constant term.

Take an ordinary Levi induction and its integration data $D$, with the
unipotent radical cell statement. Let $C$ be a linear map of test spaces
realizing the component integrals on the selected global indices $s$ and
vanishing away from their local images (`RepresentsOn`). Assume smoothness
and compact support modulo the center for the source Levi tests, together
with `ApproximatesSmooth` there. Assume `ConjugacyMeasureStatement`,
`ParabolicConjugacyMeasureStatement` and `ParabolicSingleOrbitStatement`.

Write $B_b,B_c$ for orbital basis forms on the Levi and ambient group,
respectively. Both must admit orbital integral realizations up to nonzero
scalars. An `OrbitMatch` at $i\in s$ consists of lifts $x,y$ of $b,c$ in
the corresponding height domains such that $e(x)u$ belongs to the
conjugacy class of $y$ for almost every radical element $u$. Here $e$ is
the inclusion of the source height domain in the full ambient Levi.

Given one such match, `LeviOrbitalScaleStatement` asserts a unique
nonzero $k\in\mathbb C$ with the following properties. On all ambient tests,
$$
 B_b(Cf)=k B_c(f).
$$
At **every** match over $s$, `OrbitScale` holds for $l$ exactly when
$l=k$. This condition asks for quotient measures $m,n$ at the two lifts
with raw integrals $\alpha B_b,\beta B_c$, for units $\alpha,\beta$,
and a positive real $a$ satisfying
$$
 \operatorname{parabolicMeasure}(e_*m_{\rm orb},du,dk)=a n_{\rm orb},
 \qquad \alpha l=\delta(e(x))^{1/2} a\beta.
$$
The subscript denotes the orbital image measure. The radical measure and
compact probability measure are those of $D$, and $\delta$ is the radical
modulus. Thus the comparison uses the central character through the
ratios at the chosen lifts. The result leaves open the existence of
matches and equality of the coefficients for different pairs of basis
orbits in a stable class.

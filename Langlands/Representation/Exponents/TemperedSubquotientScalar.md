# Scalar actions in subquotients of a tempered Jacquet module

`Langlands.Aubert.General.RepresentedParabolic.TemperedSubquotientScalarStatement`
is an internal consequence of the Library's normalized exponent condition and
the decomposition into generalized weights. It isolates a step in applying
the tempered implication of AGIKMS, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3, Appendix C,
pp. 164–167, especially Theorem C.1.3 on p. 167, to Lemma 7.2.3 on p. 125
(`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The source reads off the real exponent of a general linear central character
from an irreducible constituent. The statement here concerns the underlying
passage from a subquotient to a character of the entire Levi split component.

Let $G$ be connected reductive over a Hausdorff nonarchimedean local field $F$,
with locally compact nonarchimedean rational points in `pointTopology`. Fix an
actual parabolic $P$, rational Levi $M$, geometric unipotent radical $U$,
multiplication isomorphism and split component $A$ of $M$. Take a smooth
complex representation $\pi$ of $G(F)$ satisfying `IsNormalizedExponentTempered`.
For a nonzero representation $\sigma$ of the image of $M(F)$, suppose a
subrepresentation $S$ of the normalized Jacquet module maps onto $\sigma$ by
an intertwiner. The two carrier universes may differ.

Then some normalized Jacquet exponent $\chi$ of $\pi$ is a generalized
eigencharacter on $\sigma$ for $A(F)$. Its `normalizedRealPart` belongs to
`pres.nonnegCone` for every compatible presentation. At every $t\in A(F)$
acting on $\sigma$ by a scalar $c$, we have $\chi(t)=c$. This tests all such
points with the same character, even when only part of $A(F)$ is known to act
by scalars. The cone lies in the full real character space of $A$.

Admissibility of the Jacquet module suggests this formulation. The generalized
weights on $S$ span, so some weight survives in the quotient. A nonzero image
of a generalized weight vector determines the value at each scalar action.
This requires neither semisimplicity nor an irreducibility or finite-length
hypothesis. Comparing the scalar with a determinant twist and orienting the
parabolic are separate steps. This module states the proposition.

# Orthogonal complements for the direct trace calculation

`Langlands.Endoscopy.Tempered.traceWeilData` constructs the comparison data
using the trace normalization in AGIKMS, [arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3),
Appendix D.5. The argument uses the following linear algebra.

1. `MatrixTrace.realizes` supplies symmetry and nondegeneracy on each of
   the three matrix spaces. On the endoscopic sum, testing against each
   summand separately proves nondegeneracy. Apply `triangularWeil` to $z$
   to see that the restriction $b$ to $S$ is nondegenerate.
2. Since $\iota^*\beta=b$, the map $\iota$ is injective and its range
   meets its orthogonal complement $R$ trivially. Finite dimensionality
   and symmetry give $V=\iota(S)\oplus R$. The resulting isomorphism $d$
   sends $(s,0)$ to $\iota(s)$. On the other side the two given vanishing
   conditions show that $S$ is orthogonal to $U\oplus W$.
3. For each decomposition the pairing on the complementary part is
   nondegenerate. A vector in its radical pairs trivially with the toral
   part as well, so vanishes by nondegeneracy of the whole pairing.
   Expanding the diagonal and dividing by two gives a sum of quadratic
   forms, with the same toral term $b(s,s)/2$ on both sides. Its polar
   form is $b$. The inverse linear isomorphisms are continuous additive
   isomorphisms for the module topologies.
4. `Triangular.secondDegree` supplies the second-degree characters for
   the two complementary trace forms. Using each form unchanged gives
   `RootRescaling.same` with sign one. The `epsilonProduct` functions are
   nonzero and `classicalTate` identifies their values at $\psi$ with the
   required Tate products. The given comparison now supplies the Whittaker
   relation for `WeilData`.
5. The two coordinate subspaces of $U\oplus W$ are isotropic. Apply the
   final implication of `minimalKottwitz` with equal common and endoscopic
   torus epsilon functions. This proves the two numerical identities for
   the auxiliary trace forms. Evaluating the two inverse isomorphisms on
   the embedded toral vectors gives the coordinate assertion.

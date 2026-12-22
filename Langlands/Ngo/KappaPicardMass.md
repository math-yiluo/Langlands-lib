# Local Picard mass with a character

`Langlands.Ngo.KappaPicardMassStatement` specializes the local mass calculation to the Lie lattice test. It is a conditional form of the formula in Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS **111** (2010), Proposition 8.2.5, pp. 144–146. It uses a `ReductiveLieOrbit` with centralizer $J$, an integral model $\mathcal J$ of $J$, and `ReductiveLieOrbit.PicardData` for the orbit and model.

The presentation identifies the fixed rational actions, the geometric orbits and the integral tests. It identifies the Picard space with the quotient of the extended centralizer by integral points and describes its action on the affine Springer locus in coset coordinates. It supplies the integral Lang equations, transport of stabilizers and finiteness of the skeleton of the twisted groupoid. These are explicit hypotheses. In particular, the statement uses the Lang equation directly, where Ngô uses connectedness of the special fibre.

Take a complex character $\chi$ of the local torus cohomology and a Frobenius-invariant complex character $\omega$ of the Picard points. `PicardData.MatchesWeight` says that for every geometric transporter $b$ and every extended group element $g$ giving the same rational translate, the value of $\chi$ on the invariant of $b$ is the value of $\omega$ on the Picard projection of $g^{-1}\sigma(g)$. This condition is prior to integration. The construction of compatible characters is separate.

`PicardData.weightedCount` sums over the isomorphism classes of pairs $(m,p)$ with $p\sigma(m)=m$, using weight $\omega(p)$ divided by the order of the automorphism group. For every centralizer Haar measure $dt$, under the preceding hypotheses the assertion is

$$
\operatorname{weightedCount}(\omega)
= \operatorname{vol}_{dt}(\mathcal J(\mathcal O))\,O^\chi(1_{\mathfrak g(\mathcal O)},dt).
$$

The ambient group measure gives volume one to the integral subgroup. The orbital side uses `kappaLieIntegral` and the same centralizer identification as the presentation.

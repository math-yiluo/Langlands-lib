# Real induction estimates with two Haar measures

Fix a real twisted Levi chart with `RealJData`, a Levi point $p$ and a
chamber with parabolic $P$ and radical $U$. Write $j,i$ for the Levi and
radical embeddings and $z$ for the origin. Assume that the joint weight
spaces in $\operatorname{Lie}(U)$ for the action of $j(\exp H)$ with
weights $e^{\langle\beta,H\rangle}$, for nonzero restricted roots $\beta$,
span this Lie algebra. The only measures specified separately in
`RealInductionEstimatesStatement` are Haar measures on the ambient group
and the real points of the neutral algebraic Levi centralizer of $p$.

Let $d\nu$ be the resulting ambient quotient measure, with denominator
transported by $j$. Write $Y_H=j(\exp(H)p)z$, $O_H(\dot g)=g^{-1}Y_H\theta(g)$
and $d_H$ for `realDiscriminantRoot` at $Y_H$. All approaches to zero
below are along `regularApproach`.

* For each compact set $K$, the quantities $d_H (O_H)_*\nu(K)$ are
  bounded by a common finite constant for all sufficiently small regular
  $H$. This follows by majorizing the indicator of $K$ by a nonnegative
  continuous function of compact support in the unweighted limit.
* Eventually $(O_H)_*\nu$ is regular. For every continuous character of
  the ambient group of absolute value one on the Levi and every compact
  $K$, each individual Levi density `X.density` and original face density
  `X.arthurFaceDensity` is absolutely integrable for continuous complex
  tests supported in $K$. Its absolute integral is at most $Cb$ if the
  test is bounded in norm by $b$. Here $C$ may depend on $H$, the weight,
  the character and $K$. Both densities use the zero convention of
  `weightedOrbit` for a character nontrivial on the denominator.
* There is a unique regular measure $dm$ giving the limit
  $$
  d_H\int f(O_H(\dot g))\,d\nu(\dot g)\longrightarrow\int f\,dm
  $$
  for every real continuous compactly supported $f$, with eventual
  integrability of the quotient integrand. This measure is nonzero and
  invariant under twisted conjugation. A twisted class has positive mass
  exactly when its inverse image under $u\mapsto j(p)i(u)z$ is nonempty
  and open. A finite list of such classes carries $dm$. A measurable set
  is null precisely when its inverse image under each of their orbit maps
  from the ambient group is Haar null.

This combines the real parabolic induction argument in Arthur, *The local
behaviour of weighted orbital integrals*, p. 255, formula (6.6), with the
individual integrands in Mœglin–Waldspurger II.1.2, II.1.5 and V.1.3.
The original face weights are those before descent in II.1.5, pp. 194–195.
The uniform assertion concerns the unweighted mass. Convergence of sums
with logarithmic correction factors requires separate estimates.

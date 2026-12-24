# Comparing Iwasawa heights on a pair of faces

`RelativeIwasawaStatement` gives a sufficient criterion for the height
hypotheses in [parabolic descent](RelativeParabolic.md). It is a derived
step for Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, II.1.5, pp. 194–195. The separation of the two compact
subgroups comes from the change of height in Arthur, *The local behaviour
of weighted orbital integrals*, §6, (6.1)–(6.2), pp. 250–252. This module
states the criterion without proof.

## The two heights

The ambient datum `C` is [twisted](TwistedHeight.md). The inner group
\(D\), typically a centralizer, has a homomorphism \(j\) into the ambient
rational points and an [Iwasawa family](CentralProjection/IwasawaVertices.md)
`A` with Levi \(M_D(F)\). Its compact open need not map into the ambient
level. For a chamber \(S\), write \(x=p k\) with \(p\) in the corresponding
parabolic and \(k\in A.K\). Then `ordinaryHeight` is
\[
 H_S(x)=\pi H_{M_D}(\operatorname{pr}_S p),
\]
where the logarithm uses the normalized absolute value. This reverses the
sign of `A.raw`. The definition extends by zero away from the chambers.
Positivity of the orthogonal set \((-H_S(x))_S\) is assumed.

On the Levi, \(j\) agrees with a morphism \(r_M:M_D\to M\). Restriction
of rational characters along \(r_M\), dualized and followed by `C.project`,
must equal \(\operatorname{pr}_b\circ\pi\). A source for this linear
condition is `LeviTorus.project_eq_starProjection` in
[CentralizerHeightSide](CentralizerHeightSide.md). Evaluating it on the
logarithmic height gives the common translation law for `RelativeHeights`.
The statement specifies both height functions, the inner Levi image and
the inner compact open exactly.

## Face comparison

`RelativeIwasawaFace` uses a [coarse ambient datum](IwasawaChange.md)
`T` at \(Q\) and an inner chart `J` at \(V\) with Levi \(N\). Its compact
subgroup `J.K` lies in `A.K`. The chart Levi maps to the coarse ambient
Levi through a continuous homomorphism \(\psi\), and the chart radical
maps to the coarse radical. Its conjugates by the chart Levi lie in the
kernel of each refining inner projection. Thus for \(x=i(l)n\), removing
\(n\) leaves the inner height unchanged above \(V\).

For each such refining chamber, the hypothesis `factor` writes
\(i(l)=p\,\mathrm{incl}(m)\,i(k)\) with \(p=i(r)\) killed by the inner
projection and \(\psi(r)\) in the common norm kernel. Here \(k\) lies in a
compact subgroup of \(N\) mapping into `A.K`. Its image under \(\psi\) is
compact, so all rational characters there have absolute value one too.
Only \(m\) contributes to either height. For any ambient refining chamber,
`CoarseIwasawa` identifies the projection of its height onto the space of
\(Q\) with the coarse height. This space lies in \(b\), so projecting the
Levi translation onto it removes the intermediate projection onto \(b\).
The coarse height is additive under left multiplication by \(j(x)\).
These are the two conclusions of `RelativeHeights.OnFace`, simultaneously
for every chart satisfying the criterion. Realization of the chart and
its factorizations for a particular centralizer is an input.

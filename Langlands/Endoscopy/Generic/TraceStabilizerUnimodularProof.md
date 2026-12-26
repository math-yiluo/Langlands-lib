# Proof by trace forms and a simultaneous Cayley chart

`traceStabilizerUnimodular` proves `TraceStabilizerUnimodularStatement`.
Its private lemmas repeat, for a single stabilizer, the chart calculation of
`IsometryModulusProof` and the trace identities of `TraceModulusProof`; the
chart itself comes from `isometryChart`, and the modulus computation from
`radicalUnimodular`.

Identify the skew space $V$ with its image $i(V)$ in the algebra $A$. If a
skew element $a$ pairs to zero under $(a,c)\mapsto\operatorname{tr}(ac)$ with
every skew element, test against $z-w$ with $w=b^{-1}\sigma(z)b$ for each
$z\in A$; this difference is skew because $\sigma b=\pm b$. Cyclicity and
$\sigma$-invariance of the trace give $\operatorname{tr}(aw)=-\operatorname{tr}(az)$,
hence $2\operatorname{tr}(az)=0$, and characteristic zero with nondegeneracy
of the trace on $A$ gives $a=0$. Consequently the product trace pairing
$\beta(y,z)=\operatorname{tr}(i(y)i(z))$ on $V$ is nondegenerate. Brackets
of skew elements are skew, so the same argument shows that the radical of the
alternating form $\omega_x(y,z)=\operatorname{tr}([i(x),i(y)]\,i(z))$ is the
set of $y$ with $i(y)$ commuting with $i(x)$. Conjugation by the image of an
element of the stabilizer of $x$ preserves both $\beta$ and $\omega_x$.

Near the identity, the image of the stabilizer $S$ of $x$ is cut out by the
simultaneous isometry equations for $b$ and $b\,i(x)$: once
$\sigma(z)bz=b$ holds, the second equation reduces by cancellation to
commutation of $z$ with $i(x)$, which by equivariance and injectivity of $i$
is membership in $S$. The analogous linear equations cut out the radical of
$\omega_x$. Applying `isometryChart` to this pair of forms gives a
`LocalHaarChart` $d$ of $S$ on the radical together with the Cayley equation
$\rho(d(y))(1-i(y))=1+i(y)$ and invertibility of $1-i(y)$ for $y$ near zero.
For $u\in S$ the linear action $T$ of $u$ on $V$ preserves the radical, and
the Cayley equation shows that $d(Ty)=u\,d(y)\,u^{-1}$ near zero. Now
`radicalUnimodular` gives modular character one at every $u\in S$, and
`ModularCharacter.isMulRightInvariant_of_modularCharacter_eq_one` turns this
into right invariance of every left Haar measure on $S$.

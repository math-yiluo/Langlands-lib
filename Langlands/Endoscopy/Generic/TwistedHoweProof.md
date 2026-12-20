# Proof of the twisted expansion criterion

`twistedHowe` proves `TwistedHoweStatement` by applying the Fourier dilation
argument on $Y$ before varying the first tensor factor. Let $T$ be the given
Fourier transform and $L$ the annihilator of $U$. Write
$R_n(f)=Q(x\mapsto f(t_n^2 x))$ for the dilate of $Q$ by $t_n^2$.
`HoweGerm.dilate_support` gives invariance. By `HoweGerm.offFiber`, $R_n$
eventually kills each test vanishing on $\chi^{-1}(\chi(0))$. In fact,
compactness of $K$ and continuity of $\chi$ ensure that $\chi(t_n^2 K)$
eventually misses the image of the support of such a test. Invariance of
$\chi$ extends this separation to the orbits through $t_n^2 K$.

`HoweGerm.uniform` uses the finite orbit data and the finite-dimensional
restriction bound to choose one $n$ and coefficients for $R_n$ on the entire
subspace of tests invariant under translation by $L$. Put $s=t_n^2$. Take
$\varphi$ supported in the intersection of the chart source, the neighborhood
defining the germ for $v$, and $sU$. Then `HoweGerm.onLattice` puts the test
$x\mapsto T\varphi(s^{-1}x)$ in this subspace. Applying $R_n$ to it returns
$Q(T\varphi)$. By square homogeneity each coefficient in the expansion of
$R_n$ acquires a factor $r^d$, where $r$ is `dilationRadius (t n)` and $d$
is `D.dim` for a regular term or `D.lowerDim j` for the lower term indexed by $j$.

For this same neighborhood `GermDilation.transport` gives the chart test $f$,
identified with `chartTransport` by `chartTransport_eq`. For any normalized
$u$, apply `twistedPush` with both second factors equal to $f$, translating by
the identity and using scalar one. Thus $P(u,f)-P(v,f)$ belongs to
`twistedDifferences μ θ`, which $\Theta$ annihilates by hypothesis. Hence
$\Theta(P(u,f))=\Theta(P(v,f))=Q(T\varphi)$ with the same coefficients
and neighborhood for every mass-one $u$.

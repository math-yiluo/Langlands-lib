# Passing fixed-group lattice isolation through a twisted lift

The module proves `TwistedIsolationStatement` as `twistedIsolation`, at the universe levels of the statement. It combines the fixed-group results `Tempered.orbitCell` and `Tempered.latticeTest` with the comparison `twistedPush` of `TwistedPushProof`.

## Uniqueness of the chart transport

`chartTransport_eq` shows that `chartTransport e φ` equals any test $b$ with `InChart e φ b`. By definition `chartTransport` chooses some such test $b_0$ when one exists, and one does. On the chart target both $b_0$ and $b$ are given by $\varphi$ at the inverse image under $e$. Off the target both vanish by their support bounds.

## The isolation

Fix a neighborhood $U$ of zero in $X$. The proof checks the clauses of `IsolatesCompact` for all sufficiently large $n$.

`Tempered.orbitCell`, applied to the orbit patch at $z$ of the selected regular distribution, gives three eventual properties of the scaled lattices $t_nL$ and the dual cells
$$ S_n=t_n^{-2}z+(t_nL)^\perp . $$
First, $t_nL$ eventually lies in $U\cap e.\mathrm{source}$, a neighborhood of zero since $0\in e.\mathrm{source}$. Second, every test equal to the indicator of $S_n$ has value one on the selected regular distribution. Third, for each square-homogeneous distribution whose support misses $z$, such tests eventually have value zero. The third property applies to each other regular distribution and each lower distribution by the support hypotheses. The index types are finite, so `eventually_all` makes these vanishings simultaneous.

Take $n$ large enough for all of these, for the common phase hypothesis and for the push hypothesis. `Tempered.latticeTest`, applied to the lattice $t_nL$, the center $t_n^{-2}z$ and the fixed-group compact test $(c\,n).f$, gives a Lie test $\varphi$ supported in $t_nL$ and a test $b$ on $H$ supported in $e(t_nL)$ with $b(e(y))=\varphi(y)$ on the chart source. The Fourier transform of $\varphi$ is the indicator of $S_n$, and $D(b)=D((c\,n).f)$ for every conjugation-invariant distribution $D$ on $H$. These support and value conditions say `InChart e φ b`, so `chartTransport_eq` gives `tensorLift e P u φ = P u b`.

The test $\varphi$ is supported in $U$. Its Fourier transform has value one on the selected regular distribution and zero on all the others. The push hypothesis supplies $v$ and $a$ with $d\int v=1$ and $P(v,(c\,n).f)=(C\,n).f\circ q_a$, where $q_a(x)=a\,x\,\theta(a)^{-1}$ is `twistedTranslation θ a`. Then `twistedPush`, with first tests $u$, $v$ and second tests $b$, $(c\,n).f$, gives
$$ P(u,b)-d\,(C\,n).f\in\mathrm{twistedDifferences}(\mu,\theta), $$
which is the remaining clause.

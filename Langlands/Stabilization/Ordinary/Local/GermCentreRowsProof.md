# Recovery from ambient regular rows on a cut of the stable fibre

`germCentreRows` first proves detection on the full centre. Given a quotient
test whose evaluations vanish near the parameter on the ambient regular
locus, shrink the parameter neighborhood to a clopen neighborhood. Cut a
representative test by its inverse image. The normalized cutoff formula
gives zero at every ambient regular index, so `leviSeparation` places the
cut test in the orbital kernel. On the smaller neighborhood the cut test
has the original evaluations. They therefore vanish there at all regular
indices of the Levi.

Write $H$ for the full regular filter, $K$ for its restriction to the given
orbit cut, $V$ for the ambient regular locus and $R$ for the restriction
of $K$ to $V$. Apply `germCentreCut` to restrict detection to $K$, identify
$B=\mathrm{sourceOver}(M,O)$ with the geometric dual for $K$ and obtain
the restricted representative $b=P\circ g$ by transposing the cutoff.
The restricted dual lies in the dual for $H$ because eventual vanishing
passes to the finer filter. Finite dimensionality thus descends from the
local test quotient at $H$ to both duals and to the local quotient at $K$.

If $B\le N$, then $g(\mathrm{eval}_i)$ eventually belongs to $N$ along
$R$, since it agrees along $K$ with $b(\mathrm{eval}_i)\in B$. Conversely,
given eventual membership along $R$, take the set $W$ of indices where
membership in $V$ implies $b(\mathrm{eval}_i)\in N$. Agreement with $g$
shows $W\in K$. By `IsGerm.map_regularSpan`, the image under $b$ of the
span of evaluations on $W\cap V$ is $B$. Its generators map into $N$,
so $B\le N$.

The original representative $g$ reproduces each fixed test eventually on
$R$. Together with the subspace criterion this gives interpolation,
recovery and independence for every finite basis of $B$ by
`rowGermCoordinates`. For an arbitrary linear functional $c$ on
distributions, apply the criterion to the kernel of
$\delta\mapsto\delta(f)-c(\delta)$. An eventual identity
$\mathrm{eval}_i(f)=c(g(\mathrm{eval}_i))$ along $R$ puts $B$ in this
kernel. Conversely, use eventual membership of $g(\mathrm{eval}_i)$ in
$B$ itself and the germ identity at $f$.

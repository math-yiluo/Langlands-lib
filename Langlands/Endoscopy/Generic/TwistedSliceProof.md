# Proof of twisted descent on a slice

`twistedSlice` proves `TwistedSliceStatement`. It uses the strict ultrametric
change of variables on two maps to implement the local volume comparison in
Varma, *On descent and the generic packet conjecture*, proof of Proposition
4.8(a), §4.3, pp. 130–131.

`twistedSeparation` and the characteristic root bound show that each
nonempty fiber in $G\times V$ is a single $H$-orbit. To compute the local
volume factor, fix $(g,m)\in G\times V$.
Translate `sliceSource` on the left by $(g,1)$, and `sliceTarget` on the left
by $(g,1)$ and right by $(\theta(g)^{-1},1)$. These translations preserve
product measure. The lemma `translate` applies `strictDensity` to each map
in a translated chart, giving local homeomorphisms $d,t$ with volume factors
$\Delta(A),\Delta(B)$ measured from the same parameter space.

Compose $t$ with $d^{-1}$. Its first coordinate is twisted conjugation, since
$\theta$ fixes $\iota(H)$. Restrict the source to $G\times V$ and require
that for a parameter $(s,w)$ in use the point $(s,0)$ also belongs to the
source of $t$. This is an open condition at the center. Equality of the
first coordinates of two images now forces equality of the slice parameters
$s$ by injectivity of $t$ on the points with second parameter zero. For this
common $s$, right multiplication by $j$ in the second image coordinate is
equivalent to the prescribed action in the original domain, by injectivity
of $\iota$ and the group laws.

Write $r$ for the restricted chart and $\alpha=\mu\otimes\nu$. For a
compact subset $W$ of its source, $L=d^{-1}(W)$ is compact. Apply both
volume formulas to $L$, using the same additive Haar measure $\omega$.
The hypothesis $\delta\Delta(A)=\Delta(B)$ gives

$$\delta\alpha(W)=\delta\Delta(A)\omega(L)=\Delta(B)\omega(L)=\alpha(r(W)).$$

Now `fiberCharts` gives the finite partition and `twistedSubmersion`
constructs a single pushforward satisfying the adjoint identity, support
bound and pointwise formula with factor $\delta^{-1}$. The derivative
comparison is assumed at every $m\in V$. This gives the formula throughout
$V$ without a semisimplicity restriction.

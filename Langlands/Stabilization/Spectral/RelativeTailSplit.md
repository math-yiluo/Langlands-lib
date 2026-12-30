# Split coordinates for the relative truncation tail

`RelativeTailSplitStatement` expresses the pairing against the tail of
canonical truncation as a sum of integrals of pairs of truncated sections.
It is derived from the one-sided chamber expansion in `RelativeTailPairingStatement`,
parabolic disintegration with radical averaging and the projection identity
`RelativeTruncationProjectionPairingStatement` on the Levi fibres.

Fix induction data over a number field, a maximal split torus, a generic
cocharacter and relative root reflection data. Assume bijectivity of
restriction to the torus at the minimal parabolic. Assume that the given
maximal compact $K$ is Iwasawa for every standard parabolic and satisfies
positive torus compatibility for every indicated Siegel setup.
Write $\Delta$ for the simple relative roots.

There are a real threshold $c$ and positive real constants $w_S$ indexed
by finite sets of characters, of which only $S\subsetneq\Delta$ are used.
Let $\alpha(T)>c$ for all $\alpha\in\Delta$ and let $f,g$ represent the
canonical $L^2$ eigenrows $x,y$ in the sense of `RepresentsEigenrow`.
Their frames, levels and eigenvalues can be different.

For each proper $S$, write $u$ for the real coordinates indexed by
`relativeSimpleRoots` at the corresponding parabolic. Use the inverse of
`relativeSplitCoordinatesEquiv` followed by `relativeSplitPoint` to obtain
$a_S(u)$. Write $\delta_S(u)$ for the real value of
`relativeSplitCoordinateDensity`. On $M_S(\mathbb A_F)^1\times K$ use
`leviCompactMeasure`, the product of Haar measure restricted to a fundamental
domain for $M_S(F)$ and Haar probability on $K$. For $l=(m,k)$ put
$z=a_S(u)\iota_S(m)k$, where $\iota_S$ is the standard Levi inclusion.
Define
$$
 B_S(u,l)=\tau_S^G(H_0(a_S(u))-T)\,
 (\Lambda^{T,S}g)(z)\,\overline{(\Lambda^{T,S}f)(z)},\qquad
 A_S(u)=\delta_S(u)\int B_S(u,l)\,dl.
$$
Both relative truncations use the full parameter $T$ and are evaluated
at $z$, including its split component. The positive chamber test depends
only on $u$ for fixed $T$.

For almost every $u$ the function $B_S(u,\cdot)$ is integrable, and
$A_S$ is integrable for Lebesgue measure in the split coordinates.
Whenever a complete subspace $E$ has orthogonal projection $P_E$ realizing
canonical truncation at $T$, one has
$$
 \langle x,y-P_Ey\rangle=\sum_{S\subsetneq\Delta} w_S\int A_S(u)\,du.
$$
The constants and threshold are independent of $T$, $E$ and both rows.

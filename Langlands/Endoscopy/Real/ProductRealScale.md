# Scaling the mixed parameter by an odd integer

For odd $n$ the complex power map extends to a surjective continuous
endomorphism of $W_{\mathbf R}$ fixing $j$. This gives a way to change
all the plane weights in a discrete parameter without introducing any
new coincidences of summands.

## The Weil map

`Dilation.weil` sends $zj^b$ to $z^n j^b$ for $b\in\{0,1\}$. The four
products of components give multiplicativity, since complex conjugation
commutes with the power map and $(-1)^n=-1$. The last equality preserves
the relation $j^2=-1$. The map is continuous in the product coordinates.
A complex $n$-th root of any nonzero complex number exists and is nonzero
as $n>0$, proving `Dilation.surjective`.

Precomposition preserves semisimplicity on the Weil group, continuity and
the constant Deligne map. An intertwining matrix for the original maps
still intertwines their pullbacks. Conversely an intertwiner after pullback
works at every Weil element by surjectivity, proving `Dilation.injective`
on simultaneous conjugacy classes. The same holds on blocks since the two
dimensions stay fixed.

## The occurrence criterion

`Dilation.model` checks the two generators of the matrix model. On a
plane the complex coordinate gives the angular power $nk$ by multiplicativity
of the norm. At $j$ the sign stays the same since $n$ is odd. Lines are
unchanged. By uniqueness, `Dilation.realSum_eq` identifies the sum at the
scaled weights with the multiset map of the original sum. Thus the degree
stays fixed and distinctness follows from injectivity on blocks. The
Arthur factors are one by construction. Positivity and the required
parities follow from `Kind.Weight.scale`.

`Discrete.scale` consequently needs only the marked image condition in
addition to oddness and the original discreteness. For a `Problem P`,
`P.occurs_iff` characterizes occurrence at scale $n$ by oddness, the marked
image condition on the explicit sum `realSum s (P.scaled n)`, and equality
of its central character to the prescribed auxiliary character. Necessity
of oddness uses the existence of a symplectic plane. The two conditions
involving `RealData` remain inputs.

If both conditions hold at every sufficiently large odd scale,
`P.common_of_odd` applies `corrected_common` from `ProductCommonScales`.
The progression beginning at one with step twice the product of the two
moduli is odd and unbounded. The resulting common scales are for both
finite restrictions corrected at scale one.

# Compact extension from a section of the heights

The central character condition on the local tests in Arthur, *A stable trace
formula III*, §3, p. 28, motivates the following elementary construction.
It permits a compact bound on representatives for the central action even
when a nonzero equivariant function meets infinitely many heights.

`HeightSection D Z T` says that every point can be translated by $Z$ to
one of the heights in $T$, and two heights in $T$ related by such a translation
are equal. No uniqueness of the translating element is required. In
`selectedHeight_section` the range of `selectedHeight D Z` works because
translation leaves the orbit of the height unchanged. Only attained heights
matter.

Suppose $f$ satisfies $\zeta(z)f(zx)=f(x)$ for all $z$ of zero height shift.
`HeightSection.extend` defines $g(x)=\zeta(w)f(wx)$ using any $w$ taking
$x$ to a selected height. Two such choices differ by a zero shift, so the
formula holds for every choice. Taking the identity gives agreement on the
section. Applying the formula with $w$ at $zx$ and with $wz$ at $x$ gives
$g(zx)=\zeta(z)^{-1}g(x)$.

`HeightSection.compact_extension` assumes $Z$ central and $f$ bi-invariant
under a compact open subgroup. Intersect that subgroup with the kernel of
the height homomorphism. This preserves the choice of translating element
under left and right multiplication, hence gives a uniform level for $g$.
Its nonzero locus is closed by local constancy. If the support of $f$ lies
in $ZC$ with $C$ compact, then $g(x)\ne 0$ implies $wx\in ZC$, so $x\in ZC$.

Finally `HeightSection.centralCompact_extension` applies
`exists_mem_centralCompact` using compactness of the central fibres of a
second chart $D'$. The section may use a projected height $D$ while the
compact test space uses the full height $D'$. The proof requires no
compactness assumption on the central fibres of $D$.

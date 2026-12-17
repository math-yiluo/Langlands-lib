# Continuous descent cocycles of twisted points

`Langlands.Ngo.Counting.schemeCocycle` proves
[`SchemeCocycleStatement`](SchemeCocycle.md). Write $\Gamma=\operatorname{Gal}(\bar k/k)$,
$P=G(\bar k)$, and let $\sigma$ be geometric Frobenius. The coefficient action
on $P$, written additively, is the integral representation `pointModule`.
The open stabilizer assertion of `FiniteFieldPointStatement` applied to $G$
gives smoothness by `IsSmoothRep.of_isOpen_stabilizer`. Applied to $X$, the
same result gives open stabilizers and positive Frobenius periods for
geometric points.

## Realizing the prescribed value

Fix a twisted point $(x,p)$, so $p\cdot\sigma(x)=x$. Quasi-compactness of
the geometric stabilizers gives finite order for each element fixing $x$
by `GeometricStabilizerStatement`. These stabilizer and period properties
are the two inputs to [`twistedClass`](TwistedClassProof.md). Indeed, for
a positive period $r$ of $x$, iterating the fixed-point equation shows that
$p\sigma(p)\cdots\sigma^{r-1}(p)$ fixes $x$. Its class is $[p]^r$, so
$[p]$ has finite order in the coinvariants.

The lemma `realize` chooses $n>0$ killing $[p]$ and hence $b\in P$ with
$p^n=b\sigma(b)^{-1}$. In the additive module $A$ this reads
\[
 n p=(\sigma-1)(-b).
\]
Thus the image of $p$ in $A/(\sigma-1)A$ has finite additive order.
By `hasVanishingNorm_iff_isOfFinAddOrder` some positive partial norm of
$p$ vanishes. Geometric Frobenius is a generator of $\widehat{\mathbf Z}$-type
by `isZHatGenerator_geometricFrobenius`, so
`IsZHatGenerator.exists_cocycle_of_hasVanishingNorm` gives a continuous
cocycle $z$ with $z(\sigma)=p$. This uses the
[norm criterion](../../Cohomology/Profinite/H1TorsionProof.md) on the
specified element, so the value is exact even when $p$ has infinite order.

For uniqueness, subtract two cocycles with this value. Their difference
is locally constant, has zero differential and vanishes at $\sigma$.
`IsTopologicalGenerator.cocycle_eq_zero` makes it zero everywhere.
Injectivity of `cocycleFun` then gives equality of the two cycles.

## The equation on the full Galois group

The map $g\mapsto g(x)$ is locally constant since $g^{-1}y$ fixes $x$ for
$y$ near $g$. The proof checks the group law for coefficient change by
composing the maps of test schemes. As $z$ is locally constant too, so is
$F(g)=z(g)\cdot g(x)$. The cocycle law gives $z(1)=1$, hence $F(1)=x$.
Naturality of the scheme action under coefficient change gives
\[
 F(\sigma g)=z(\sigma)\cdot\sigma(F(g)).
\]
The equation for $(x,p)$ now gives $F(\sigma^i)=x$ by induction for all
$i\ge 0$. Compactness of $\Gamma$ and `denseRange_zpow_iff_pow` give
density of these nonnegative powers. Local constancy extends the equality
to every $g\in\Gamma$.

## Arrows and the weight

For an arrow labelled $h$ from $(x,p)$ to $(y,q)$ we have
$q=hp\sigma(h)^{-1}$. Let $z,w$ be the corresponding cocycles. In additive
notation the coboundary of the constant zero-cochain with value $h$ is
$d h(g)=g(h)-h$. The cocycle $z-d h$ agrees with $w$ at $\sigma$.
By uniqueness they agree everywhere, giving
\[
 w(g)=h z(g) g(h)^{-1}.
\]
The composite `toCycles_comp_homologyπ` vanishes, so the coboundary maps
to zero in continuous cohomology. Consequently $[z]=[w]$, and assigning
`pointClass` of the chosen cocycle to each object defines the required
`Weight` with values in `pointH1`.

# Hypercocycles and the larger compact kernel

The source is T. Kaletha, *Covers of reductive groups and functoriality*,
arXiv 2209.14357v2, Definition 2.1.9 and the comparison after it on pp. 11–12,
and the start of §2.3 on pp. 20–21
(`kaletha-covers-2209-14357-v2`, SHA-256
`0af7344c026fe891dba6789fccf2cdbd1dfa71a114f0bba1009a42f9290764c1`).

## Coefficients and conventions

Let $f:N\to M$ be an equivariant homomorphism of integral modules for a
topologized group $\Gamma$. In the application $\Gamma$ is the absolute
Galois group, $M=X_*(T)$ for the universal maximal torus and
$N=X_*(T_{\rm sc})$. Thus precomposition with $f$ on complex characters
is the map $\widehat T\to\widehat T_{\rm ad}$. Write $\bar z$ for
`adjointCocycle f z`, the induced image of a normalized locally constant
two-cocycle as in `Langlands.Endoscopy.Cover.PseudoFundamental`.

`HyperCocycle f` is the discrete abelian group of pairs $(z,c)$ with $c$
a locally constant cochain in `DualPoints N` satisfying
$$c(\sigma)\,\sigma(c(\delta))=c(\sigma\delta)\bar z(\sigma,\delta).$$
In particular the differential here has positive sign. `BarFundamental f`
is its Pontryagin dual, the kernel of (2.1.2). For $p^n=1$,
`hyperCharacter f p` evaluates characters at $p$ with values in the
complex $n$th roots of unity. The motivating order-two example is (3.1.3).

## Comparison of kernels

`HyperCocycleStatement` asserts that the dual is a compact Hausdorff
topological group. In `HyperClass f` two pairs agree precisely when their
first components agree and the ratio of their second components has the
form $\sigma\mapsto a\sigma(a^{-1})$. Consequently evaluation on such
pairs killed by $n$ agrees on the dual of the quotient, via the dual of
`hyperClass f`. The first component is still a cocycle, with no quotient
by two-coboundaries.

For any equivariant surjection $g:M\to L$ killing $f(N)$, `centralPair`
embeds the two-cocycles with values in `DualPoints L` by $z\mapsto(g^*z,1)$.
The dual map is surjective and its composite with the dual of first
projection equals the dual of $g^*$. For the quotient $L=\pi_1(G)$ this
is the factorization from the torus kernel through $\bar\pi_1(G)$ to
$\tilde\pi_1(G)$. The assertion is formulated for the module maps,
independently of the construction of those modules from a group scheme.

# Embedding the dual of the abelianization into the centre

`LeviConnectedCenterStatement` makes explicit the identification in
Kaletha, *On L-embeddings and double covers of tori over local fields*,
Amer. J. Math. **148** (2026), §6.2 p. 1280 after (6.2.1), used in
Corollary 6.2.2 p. 1281 and Definition 6.4.1(2) p. 1283. The lattice
input comes from Lemma 6.1.1(2) and its proof, pp. 1277–1278.
The source is `kaletha-tori-double-covers-2026`, SHA-256
`7527592265a5df3f5175e654c869a3a964faca2b915b26b7cdf84a9b06bcaa03`.

Assume `LeviInvariantCharactersStatement`. Let $M$ be connected reductive,
$j:S\to M$ a maximal torus split over $K/F$, and $a:M\to A$ a torus
quotient by the derived group in the fppf sense. Put $d=a\circ j$.
Given the split root pairing and any equivariant surjection
$p:X_*(S)\to N$ with kernel the coroot span, the map $d_*$ on
cocharacters factors as $f\circ p$. The statement asks for $f$ to be
equivariant and surjective with kernel exactly the torsion in $N$.
This is the integral description of $X_*(A)$ needed for dualization.

Take a `DualExtension` with kernel $D$ and centre parametrized by
$\operatorname{Hom}(N,\mathbb C^\times)$ via `Y.center`. Suppose this
parametrization coincides with pullback along $p$ followed by the given
homomorphism $i:\widehat S\to D$. The statement then identifies
$Y.\mathrm{center}\circ f^*$ with $i\circ\widehat d$ using the actual
`Data.torusDualMap`. This composite is a topological embedding with
image the connected component of $1$ in $Z(D)$, using the analytic
topology in `AnalyticDual` and the subspace topology on the centre.
The last equation expresses conjugation by an element of the extension
via the induced action of the splitting-field automorphism on
$\widehat A$. These topological and equivariance conclusions spell out
the connected-centre identification in the language of extensions.

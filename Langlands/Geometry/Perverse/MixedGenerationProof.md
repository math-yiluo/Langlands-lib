# Generation by ordinary cohomology and punctually pure sheaves

The theorem `mixedGeneration` proves
[`MixedGenerationStatement`](MixedGeneration.md) on any scheme locally
of finite type over the finite base field. Throughout, $H^i$ denotes
ordinary cohomology, and a Weil sheaf stands for its complex in degree
zero. The proof uses the finite filtrations and cohomological weight
convention of Beilinson, Bernstein and Deligne, *Faisceaux pervers*,
§§5.1.5 and 5.1.8, pp. 126–127, with one embedding $\iota$ and real
weights here.

## Reconstructing a bounded complex

Let $P$ be a strictly full triangulated subcategory containing all
$H^i(K)$. Boundedness places the cohomology of $K$ in some interval
$[a,a+n)$ with $n$ a natural number. The lemma `ofOrdinaryCohomology`
uses induction on $n$ for all complexes with cohomology in this interval.
If $n=0$, the lower and upper bounds force the complex to be zero.

For $n>0$, let $d=a+n-1$. The ordinary truncation triangle is
$$
A\longrightarrow K\longrightarrow Z\longrightarrow A[1],
\qquad A=\tau_{<d}K,\quad Z=\tau_{\ge d}K.
$$
Below $d$ the first map induces isomorphisms on cohomology. At and above
$d$ the cohomology of $A$ vanishes. Induction thus puts $A$ in $P$.
The second map induces an isomorphism in degree $d$, the only possible
nonzero degree for $Z$. The single-degree comparison identifies $Z$
with $H^d(K)[-d]$, which belongs to $P$ by shift stability. Extension
closure gives $K\in P$.

## The two mixedness tests

An upper bound $w$ on $K$ gives the bound $w+b$ on $H^b(K)$ for every
$b$. Conversely, suppose that for each $b$ there is some bound for
$H^b(K)$. By `isMixedOfWeightsAtMost_toComplex_iff` each of these sheaves
in degree zero belongs to [`WeilMixed`](WeilMixedProof.md). Applying the
truncation argument to this triangulated subcategory gives mixedness of
$K$ even though the sheaf bounds may depend on $b$.

Now assume $P$ contains every punctually $\iota$-pure sheaf, of any real
weight. For a mixed sheaf $F$, `ofMixedSheaf` uses
`WeilSheaf.isMixedOfWeightsAtMost_iff_filtrationClosure` and inducts on a
finite filtration. The initial object is zero. At each step, the previous
term embeds in the next with punctually pure cokernel. The distinguished
triangle of this short exact sequence places the next term in $P$. Thus
$F\in P$. Applying this to every $H^b(K)$ and then to $K$ by truncation
proves the generation assertion for mixed complexes. Conversely, take
$P$ to be `WeilMixed` itself. It contains every punctually pure sheaf by
the one-step filtration, so membership in every such $P$ implies mixedness.

# Truncating the normalization of a spectral order

`Langlands.Ngo.LinearSpringer.dimensionLength_of_spectral` derives
`DimensionLengthStatement` from `SpectralOrderStatement` and
`SpectralNormalizationStatement`. Write $O=k[[t]]$, $F=k((t))$,
$B=O[x]/(P)$, $E=F\otimes_O B$ and $B^\flat$ for the normalization in $E$.
Here $k$ is a field and $P$ is monic of positive degree and separable over $F$.

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§3.6.1–3.6.3,
p. 46, describes the geometric points of the neutral component of the local
Picard group as $(B^\flat)^\times/B^\times$ and gives its dimension as
$\delta=\dim_k(B^\flat/B)$. The argument below establishes the algebraic
length and reduction formulas over any field $k$.

## A common denominator

The generic fibre equivalence in `SpectralOrderStatement` sends $1\otimes b$
to `orderMap P b`. In `exists_pow_smul_eq_orderMap`, induction on tensors
shows that for each $x\in E$ some $t^m x$ lies in the image of $B$. For a
pure tensor $c\otimes b$, use the localization description of $F$ to find
$m$ with $t^m c\in O$. For a sum, add the two exponents.

`SpectralNormalizationStatement` gives a finite $O$-generating set of
$B^\flat$. In `exists_conductor` take the supremum $N$ of the exponents
for these generators. Induction on their span proves $t^N B^\flat\subseteq B$.

## Length at any such exponent

Write $Q=B^\flat/t^N B^\flat$ and $T$ for the image of $B$ in $Q$.
`isFiniteLength_truncatedNormalization` factors the algebra structure on $Q$
through $S=O/(t^N)$. Since $t^N$ is a nonzero divisor, $S$ has finite
length over $O$ by `isFiniteLength_quotient_span_singleton`. Thus $S$ is
Artinian. The finite $S$-module $Q$ is Artinian over $S$ and hence over $O$
by surjectivity of $O\to S$. It is also finite over the Noetherian ring $O$.

If an element of $B^\flat$ reduces into $T$, subtract a lift in $B$.
The difference belongs to $t^N B^\flat\subseteq B$, so the element itself
lies in $B$ (`mem_range_of_mk_mem`). Thus the surjection $B^\flat\to Q/T$
has kernel the image of $B$. The resulting `normalizationQuotientEquiv`
identifies the $O$-modules $B^\flat/B$ and $Q/T$. In particular,
`isFiniteLength_normalizationQuotient` gives finite length for $B^\flat/B$.

The residue map on $O$ sends each series to the same class as its constant
term. This gives the linear equivalence from $k$ to the residue field used
in `length_residueField_powerSeries`. The residue degree in
`IsLocalRing.length_restrictScalars` is therefore one. Restricting scalars
to $k$ preserves length, and `Module.length_eq_finrank` identifies this
finite length with $\delta$ in `length_normalizationQuotient_eq_delta`.
Finally `length_truncatedNormalization` applies `Module.length_eq_add_of_exact`
to $0\to T\to Q\to Q/T\to 0$, giving $\ell_O(Q)=\ell_O(T)+\delta$.

## Lifting and detecting units

`units_map_truncation_surjective` handles $N=0$ using the unique unit of
the zero ring. When $N>0$, every maximal ideal of $B^\flat$ contracts to the
maximal ideal of $O$ by integrality. Thus $t$ lies in the Jacobson radical
(`algebraMap_X_mem_jacobson`), as does the ideal $t^N B^\flat$. Lift a unit
of $Q$ and its inverse to $a,b\in B^\flat$. Since $ab-1$ lies in the radical,
$ab$ is a unit and so is $a$.

For `unit_criterion`, suppose the reduction of a unit $u$ comes from a unit
of $T$. Both $u$ and $u^{-1}$ reduce into $T$. By `mem_range_of_mk_mem` they
come from elements of $B$, which multiply to one by injectivity of
$B\to B^\flat$ from `SpectralOrderStatement`. Conversely, the map $B\to Q$
with codomain restricted to $T$ carries every unit of $B$ to a unit of $T$.

# Transfer of integrals over strictly upper entries

In `Langlands.KazhdanPatterson.KPArchRadial`, let $a$ be a complex diagonal
of length $k$. The matrix $T(a,z)$ (`triangularMatrix`) has diagonal $a$,
entries $z$ indexed by `GeneralLinear.UpperEntryPair k` above the diagonal
and zeros below it. `triangularIntegral` is
\[
 I(a,F)=\int F(T(a,z))\,dz
\]
for complex-valued functions on complex square matrices. The measure is
product Lebesgue measure on the entries themselves.

`triangularIntegral_pow` gives $I(a,F)=I(a^n,G)$ when $n>0$, all $a_i$
are nonzero, the functions are measurable and the two displayed types of
integrand are integrable, with the following matching condition. For any
strictly increasing positive tuple $x$ of length $k$, if $T,S$ have squared
singular values $x,x^n$ respectively in the sense of `HasSingularSquares`,
then $F(T)=\mathrm{triangularWeight}(n,x) G(S)$. Tuple powers are entrywise.
`triangularIntegral_pow_of_compact` gives the same conclusion for continuous
compactly supported tests under this matching condition.

This is a product-measure consequence of `KPArchRowExtension`. The index
set in size $k+1$ decomposes into upper entries of the trailing square and
$k$ first-row entries. Splitting a product measure along this disjoint sum
and reindexing gives the measure-preserving map `mergeRow`. Its matrix is
exactly the row extension used in `rowIntegral`. Fubini and induction give
`triangularIntegral_eq_rowIntegral`, starting with a point mass for the
empty index set. Applying this identity on each side allows the use of
`rowIntegral_pow`. For compact support, the projection of the topological
support onto the strictly upper entries is compact and contains the support
of the restricted function. Continuity follows entrywise, giving the
integrability required for Fubini.

# Ordering pure factors by splitting inversions

`Langlands.Geometry.Perverse.weightFiltration` proves
`WeightFiltrationStatement`. Its hypothesis `PureExtVanishing` in the
specified perverse degree $n$ is the only arithmetic input besides the
fact, from `arithmeticExtensions` (`ArithmeticExtensionsProof`), that
the zero object is pure of weight $0$.

The ordering step adapts the splitting argument of Beilinson, Bernstein
and Deligne, *Faisceaux pervers*, Astérisque 100 (1982), proof of
Lemma 5.3.6, used there for Theorem 5.3.5, printed pp. 136–137: an
extension of a lighter pure quotient by a heavier pure subobject splits.
BBD argue by induction on length in an abelian category. The Lean
proof works with distinguished triangles and rearranges a finite series
by swapping adjacent factors that are out of order.

## The general part

The private lemmas work in any triangulated category $C$ with a family
$P_s$ of object properties indexed by real weights $s$. Write $U*V$ for
Mathlib's `ObjectProperty.extensionProduct`: the objects $X$ with a
distinguished triangle $A\to X\to B\to A[1]$, $A\in U$, $B\in V$. The
hypothesis is that every morphism $B\to A[1]$ with $B\in P_v$, $A\in P_w$
and $v<w$ is zero.

`swapExtensions`: if every morphism from an object of $V$ to the shift
of an object of $U$ vanishes, then $U*V\subseteq V*U$. The connecting
morphism of a triangle exhibiting $X\in U*V$ is zero, so $X\cong A\oplus B$
by `exists_iso_binaryBiproduct_of_distTriang`. A distinguished triangle
$B\to Y\to A\to B[1]$ with zero connecting morphism exists, and
$Y\cong B\oplus A$ by the same lemma. Braiding the biproduct and closure
of $V*U$ under isomorphisms give $X\in V*U$.

`orderedSeries m w` is defined by recursion: for $m=0$ it is the zero
objects, and for $m+1$ it is the union over $s\le w$ of
`orderedSeries m s` $*\,P_s$. So it records a series with $m$ factors
whose weights are nondecreasing and bounded by $w$.
`orderedSeries_mono` says that raising $w$ enlarges it.

`insertFactor`: if $v\le w$, then
`orderedSeries m w` $*\,P_v\subseteq$ `orderedSeries (m+1) w`. The proof
is by induction on $m$. For $m=0$ take $s=v$. Otherwise the first term of
the triangle lies in `orderedSeries m' s` $*\,P_s$ for some $s\le w$. If
$s\le v$, the triangle already exhibits membership with last weight $v$.
If $v<s$, associativity of the extension product
(`ObjectProperty.extensionProduct_assoc`, which uses the octahedral
axiom) moves $X$ into `orderedSeries m' s` $*\,(P_s*P_v)$.
`swapExtensions` turns $P_s*P_v$ into $P_v*P_s$, and associativity in
the other direction gives `(orderedSeries m' s` $*\,P_v)*P_s$. The
induction hypothesis with bound $s$ absorbs the inner product into
`orderedSeries (m'+1) s`, and $s\le w$ finishes the step.

`orderFactors`: if every object of $R$ lies in some $P_w$, then every
object of `R.extensionProductIter m` lies in `orderedSeries (m+1) w` for
some $w$. For $m=0$, a single object $K$ of weight $w$ is the middle term
of the inverse rotation $0[-1]\to K\to K\to 0$ of the contractible
triangle on $K$, whose first term is zero. For $m+1$,
`extensionProductIter_succ'` gives a triangle with first term in the
$m$-fold product and third term in $R$, of some weight $v$. The first
term is ordered with some bound $w$, hence with bound $\max(w,v)$, and
`insertFactor` inserts the factor of weight $v$.

`expandSeries` unfolds membership in `orderedSeries m w` into objects
$F_0,\dots,F_m$ with $F_0=0$ and $F_m=K$, a monotone sequence of weights
$a_j\le w$ and, for each $j<m$, a distinguished triangle
$F_j\to F_{j+1}\to Q_j\to F_j[1]$ with $Q_j\in P_{a_j}$. Beyond the
last index the objects are constantly $K$ and the weights constantly the
last weight.

`finiteExtensions`: if $R$ holds for the zero object, then
$S=\bigcup_m$ `R.extensionProductIter m` contains zero and is closed
under isomorphisms and extensions. For isomorphisms, monotonicity in $m$
(`monotone'_extensionProductIter`, which uses that $R$ contains zero)
moves to the $(m+1)$-fold product, which is an extension product and so
closed under isomorphisms. For extensions, `extensionProductIter_add`
concatenates the two iterated products along the given triangle.

## The theorem

Let $t$ be the middle perverse t-structure. Take
$P_w(A)$: $A$ is in perverse degree $n$ (both `t.IsLE A n` and
`t.IsGE A n`) and `ArithmeticPure ι w X A`. Take $R(A)$: $A$ is in
perverse degree $n$ and pure of some weight. Then `HasPureFactors ι X n`
is exactly $S$ above, and `PureExtVanishing ι X n` is the vanishing
hypothesis of the general part. The zero object lies in perverse degree
$n$ and is pure of weight $0$ because `ArithmeticPure ι 0 X` is
`ExtensionStable` by `arithmeticExtensions`. So `finiteExtensions`
makes `HasPureFactors ι X n` extension stable.

From pure factors to a filtration: `orderFactors` and `expandSeries`
produce the objects $F_j$, monotone weights $a_j$ and triangles with
pure third terms in perverse degree $n$. Induction on $j$ shows that each
$F_j$ lies in perverse degree $n$, starting from $F_0=0$ and using that
both halves of the t-structure are closed under extensions
(`t.isLE₂`, `t.isGE₂`). This is `ArithmeticWeightFiltration ι X n K`.

From a filtration to pure factors: each third term $Q_j$ is in $R$, so
lies in $S$ with $m=0$. Induction on $j$, starting from $F_0=0\in S$
and using extension closure of $S$, gives $F_j\in S$ for all $j\le m$,
in particular $K=F_m\in S$.

The two properties are therefore equal as predicates, and the extension
stability of `HasPureFactors ι X n` transfers to
`ArithmeticWeightFiltration ι X n`.

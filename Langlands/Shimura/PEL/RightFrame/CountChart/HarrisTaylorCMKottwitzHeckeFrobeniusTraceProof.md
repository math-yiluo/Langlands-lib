# The Hecke–Frobenius comparison for an arbitrary finite test

`CountChart.cmHarrisKottwitzHeckeFrobeniusTrace` proves the
[unrestricted comparison](HarrisTaylorCMKottwitzHeckeFrobeniusTraceStatement.md).
It derives the equality of alternating traces at the given small level $U$
from regular comparisons at one smaller level $U'$. The proof works on
fixed vectors. It makes no assertion about orbital matching on singular
classes.

The trace formula motivating the statement is Kottwitz, *On the λ-adic
representations associated to some simple Shimura varieties*, Invent. Math.
108 (1992), Lemma 3.2, p. 659, and §5, (5.1)–(5.3), pp. 661–663. The
finite-level descent below is a derivation using the tower and local trace
lemmas. The distinction matters because the matching on p. 662 there is
formulated on all semisimple elements, whereas the comparison used here
requires regular support at an auxiliary factor.

## Choosing the exceptional set

Fix the test $\sum_{g\in s} c(g)[UgU]$, writing $U$ also for the ordinary
level obtained by `inverseOpposite`. By
[`exists_regularCellRefinement`](RegularCellRefinement.md), choose $q_0,U'$
and the family of labels $b(x)$, $x\in X$, regular at one upper factor of
$q_0$. This family allows all strict diagonal weights and all values of the
complementary coordinate.

Use [`cmHarrisHeckeOperatorSpan`](HarrisTaylorCMHeckeOperatorSpanProof.md)
at $U'$ in degrees $0\le i<2(n-1)+1$. It supplies $t\subset X$ finite
such that each tuple of double-coset operators indexed by $x$ is a linear
combination of the tuples indexed by $t$. Its coefficients belong to the
number field $K$ and work at every coefficient place. Indeed, the tuple
belongs to a product of endomorphism spaces in a common finite-dimensional
Hecke model. It is essential to span tuples, since an alternating trace
identity for a label need not give a trace identity in each degree.

For $y\in t$ use the [regular comparison](HarrisTaylorCMKottwitzRegularHeckeFrobeniusTraceProof.md)
on the singleton $b(y)$ with coefficient one. Write $S_y$ for its exceptional
set. Lean chooses the sets for all $y$ and forms the finite union

$$S=\{q_0\}\cup\bigcup_{y\in t} S_y.$$

This is the only exclusion in the conclusion. It is made before choosing
$p$, the chart and splitting, $\theta$, $j>0$, the test datum and spherical
base change, or the coefficient place.

## Recovering the trace

Fix the allowed data at $p\notin S$. The refinement supplies a splitting
at $U'$ for the same chart. In each degree take `cmHarrisLambdaTowerExtendScalars`
over $K_\lambda$, using scalar extension to that same field as in the two
trace definitions. Let $\Delta_J(g)$ be the
[alternating trace difference](RegularCellTraceDifference.md) at level $J$,
with $\gamma=\operatorname{Frob}_{v_\theta}^{j}$, $f=B.fj$, and multiplier $n$.

1. For $y\in t$, `cellAlternatingTrace_combination` at the singleton
   converts the regular comparison to $\Delta_{U'}(b(y))=0$. The
   double-coset operator occurs on the left of both compositions.
2. Use `cellAlternatingTrace_of_span` on the simultaneous operator
   relations. Linearity gives $\Delta_{U'}(b(x))=0$ for **every** $x$.
3. Admissibility in every degree and the embedding $K_\lambda\to\mathbb C$
   obtained from `coefficientCompletionEmbedding` and `padicAlgClComplexEquiv`
   allow [descent](RegularCellTraceDescent.md) through the refinement.
   Hence $\Delta_U(g)=0$ for every $g\in s$. The complex interpolation
   coefficients chosen during descent may vary with all the fixed data.
   Their supports impose no further exceptional primes because step 2
   already gives vanishing throughout the family.
4. Apply `cellAlternatingTrace_combination` at $U$. The difference of the
   two sides is $\sum_{g\in s} c(g)\Delta_U(g)$ after mapping the coefficients
   to $K_\lambda$. This sum vanishes, also for an empty support.

## Dependency and normalization checks

* The regular comparison uses `cmHarrisKottwitzRegularSupportLefschetzAutomorphicTrace`,
  regular matching and real index tests, with the Betti comparison and
  Matsushima trace on the full tower. The multiplier $n$ remains the real
  denominator throughout descent. There is no isolation of a chosen
  occurrence and no regular highest-weight hypothesis.
* The span argument uses [`cmHarrisTowerSemisimpleHeckeModel`](../../HarrisCMTowerSemisimpleHeckeModel.md)
  via λ-adic–Betti naturality. Admissibility comes from
  [`cmHarrisLambdaTowerAdmissibleContinuous`](../../HarrisTaylorCMLambdaAdmissibleProof.md)
  and `HeckeFactorization.isAdmissible_extendScalars`. Neither step needs
  a bound on Frobenius eigenvalues.
* At the auxiliary factor `exists_regularCellAwayTrace` transports both
  levels to one equivariant endomorphism per degree. `equivariantFixedTrace`
  and `exists_regularCellTrace` handle all constituents on the smaller
  level by exactness and the ordinary general linear group trace identity.
  The proof uses no purity-based Galois comparison or final local Langlands
  correspondence. The [right-frame reduction](../HarrisTaylorCMKottwitzHeckeTraceReduction.md)
  supplies definitions of operators and traces. Its original chart
  comparison and spectral isolation are not premises of this argument.
* At the comparison prime, $B$ uses $\theta\circ\mathrm{conj}$ and the
  Frobenius place remains $v_\theta$. In the split rank-three check with
  ordered factors $(w,\bar w)$, multiplicities $(2,1)$ and $j=1$, this
  gives determinant valuations $(1,2)$ as in the
  [normalization calculation](HarrisTaylorCMKottwitzHeckeFrobeniusTraceStatement.md#origin-and-normalization).
  The refined factor lies over $q_0\ne p$, and every trace relation keeps
  the same $B.fj$ and $\gamma$. Thus descent preserves the ordered pair and
  leaves Frobenius at $w$.

The transitive axioms of the theorem are `propext`, `Classical.choice` and
`Quot.sound`.

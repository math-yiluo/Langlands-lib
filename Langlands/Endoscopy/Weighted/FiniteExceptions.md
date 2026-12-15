# A finite set of places for the local degree and unit conditions

The declarations in `Langlands.Endoscopy.Weighted.FiniteExceptions` use the
namespace `Langlands.Endoscopy.Weighted`. The two general assertions below
are propositions defined in this module. The module proves the calculation
of the excluded rational primes in an example and the implication from the
uniform assertion to that example.

## The local degree

Let $k$ be a number field in any universe. A place $v$ in `Langlands.Global.FinitePlace k`
is a nonzero prime ideal of $\mathcal O_k$. Mathlib's
`NumberField.FinitePlace.equivHeightOneSpectrum` identifies its absolute-value
model of finite places with this indexing set. Write $p_v$ for
`Langlands.Global.CompletionPadic.residuePrime v`, the rational prime below $v$.

`completionDegree v` abbreviates
\[
 d_v=[k_v:\mathbf Q_{p_v}].
\]
It takes `Module.finrank` on `v.adicCompletion k` with scalars `Padic (residuePrime v)`.
`CompletionPadic.padicAlgebra v` acts through the inverse of the canonical
identification of the rational completion with $\mathbf Q_{p_v}$ followed by
the completion map to $k_v$. `CompletionPadic.padicFinite v` supplies finite
dimensionality for this action. In particular $d_v$ includes the residue degree.

`LocalDegreeBoundStatement` asserts $d_v\le [k:\mathbf Q]$ for every such $k,v$.
The mathematical reason is that the degree over the rational completion
is one term in a sum of nonnegative degrees bounded by $[k:\mathbf Q]$
(`Langlands.Global.AdelicFunctoriality.finiteLocalDegree_sum_le` at
`CompletionPadic.rationalPlace v`). Transporting scalars along
`Rat.HeightOneSpectrum.adicCompletion.padicEquiv` preserves that dimension.
This argument requires no Galois assumption.

## A single enlargement

Fix an initial finite set $S_0$ of finite places, finite sets $N\subset\mathbf N$
and $A\subset\mathbf Q$ with $0\notin A$, and $B\in\mathbf N$. An indexed
finite family can be replaced by its set of values because the conclusions
are pointwise in those values. Either set can be empty. Put $m=\sup N$,
with $m=0$ for $N=\varnothing$. The definitions `primeCutoff` and `excludedPrimes`
give
\[
 C=\max\{B,5,m[k:\mathbf Q]+1\},\qquad
 P=\{p\text{ prime}: p\le C\}\cup
   \bigcup_{b\in A}\bigl(\operatorname{Supp}(|\operatorname{num} b|)
          \cup\operatorname{Supp}(\operatorname{den} b)\bigr),
\]
where $\operatorname{Supp}$ denotes the finite set of prime divisors and
the rational fractions are reduced with positive denominator.

`UniformFiniteExceptionStatement` asserts the existence of one finite
$S\supseteq S_0$ with the exact membership rule
\[
 v\in S\iff v\in S_0\ \lor\ p_v\in P.
\]
At every $v\notin S$ it requires $p_v>B$, $p_v>5$,
$p_v>n d_v+1$ for every $n\in N$, and `IsScaleUnit v b` for every $b\in A$.
The latter means that a unit of `v.adicCompletionIntegers k` has value in
$k_v$ equal to the image of $b$ under the rational algebra map.

For finiteness, each prime in $P$ has finite fibre by
`Langlands.GaloisRepresentation.finite_setOf_residueCharacteristic_eq`
(in `Langlands.Galois.FinitePlaceResidueCharacteristic`) and
`Langlands.GaloisRepresentation.residueCharacteristic_eq_residuePrime`
(in `Langlands.Galois.CyclotomicTwist`). Outside those fibres the degree
bound gives $n d_v+1\le C$. Neither numerator nor denominator vanishes
in the residue field, so each is a unit in the completed integers and
their ratio is again a unit. These are the reasons for the proposed bounds.

## Rational example

`rationalExcludedPrimes` computes $P=\{2,3,5\}$ for $k=\mathbf Q$,
$N=\{3\}$, $A=\{2\}$ and $B=5$. The proof uses $[\mathbf Q:\mathbf Q]=1$,
reduces the singleton supremum and union, and uses the prime factors of
$2$ and $1$ before deciding the remaining finite equality.
`rationalScaleTwo` applies `UniformFiniteExceptionStatement` in universe zero
with these data and $S_0=\varnothing$. It rewrites membership using that
calculation and evaluates both universal conclusions at the singleton values.
Thus, conditional on the uniform assertion, outside exactly the places over
$2,3,5$ we have $p_v>5$, $p_v>3d_v+1$ and $2\in\mathcal O_{k_v}^{\times}$.

## Source and scope

C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2 (2016), `moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`.
VI.1.1, p. 592, in the definition of $V_{\rm ram}$, and VII.2.1, p. 774,
in the opening local hypotheses, use $p>5$ and $p>N(G)[F_v:\mathbf Q_p]+1$
(with $F$ local in VII.2.1). VII.9.1, p. 923, in the choice of $V$, requires
the degree inequalities for two groups and the unit condition for the values
of $b$. The simultaneous finite-family formulation and the extra cutoff $B$
are derived arithmetic conditions. The example uses illustrative numbers.

The assertions concern only the given finite sets. They supply no bound on
the family arising in descent, no uniformity in arbitrary rational rescalings,
and no unramifiedness or hyperspecial model. In applications one can include
other known finite-place exceptions in $S_0$ and handle the archimedean
places separately.

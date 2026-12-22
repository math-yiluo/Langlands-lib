# Proof of adjointness by continuation

`ReflectionAdjoint.adjointContinuation` proves
[AdjointContinuationStatement](AdjointContinuation.md). The key point is to
reduce the integral to finitely many scalar functions **before** continuing it.

For a flat family $f$ take an open subgroup fixing $f(0)$ and intersect
it with $K$. Flatness and $G=PK$ imply that this same open subgroup fixes
every $f(z)$, by `MaximalReflection.mem_fixed_of_res`. Intertwining gives
invariance of all the outputs, so `output_locallyConstant` gives local
constancy of the whole function of $z$ as the group variable varies. Pairing
on the left with a single fixed section at zero preserves this local constancy.

`compact_expansion` uses compactness to obtain a finite set of functions
$p\colon\mathbb C\to\mathbb C$ as values on $K$. Their fibres are open,
hence measurable. Expanding in their indicators and integrating gives a
finite sum of these $p$ weighted by the measures of the fibres in $K$.
`cross_regular` uses this formula for both meromorphy and analyticity.
Each $p$ here is a coefficient of the given intertwiner for an algebraic
linear functional of the form $b(v,-)$.

Write $j(z)=-\bar z$. Given flat extensions $f,g$ of the sections at the
imaginary point in question, put
$$
 p(z)=\langle g(0),R(z)f(z)\rangle_K,\qquad
 q(t)=\langle f(0),R'(t)g(t)\rangle_K.
$$
Conjugating the assumed equality on $A$ and using flatness gives
$e(z)p(z)=\overline{q(j(z))}$. For the right side, precompose first by
negation. Conjugating both input and output preserves analyticity by the
corresponding differentiability criterion. Applying this to an analytic
function obtained by clearing a pole with a power of the local coordinate
also gives preservation of meromorphy.

`NormalizerComparison.eq_zero_of_meromorphicOn` applies to the difference
on $S$, since it is zero on a neighbourhood of a point of $A$ and analytic
at the chosen nonzero imaginary parameter $s$ close enough to zero. At
$s$ we have $j(s)=s$. Undoing the conjugation and using flatness again
gives the claimed identity with `MaximalReflection.pairing`. The common
interval of analyticity is chosen before the sections, as in the statement.

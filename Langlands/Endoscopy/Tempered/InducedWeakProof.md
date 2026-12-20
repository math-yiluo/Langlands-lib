# Weak comparison for Weyl-fixed normalized inductions

`Langlands.Endoscopy.Tempered.inducedWeak` proves
[`InducedWeakStatement`](InducedWeakStatement.md). Write $O$ for the sum of
intertwined traces over the Weyl-fixed Levi indices and $S$ for the weighted
endoscopic character sum. The proof produces one nonzero scalar $e$ for all
matching pairs, with the operator side scaled by $n^{-1}$ and the stable
side by $m^{-1}$.

## A test detecting the operator sum

The unique generic Levi member gives an index $b_0$ in `FixedClass` by the
fixedness hypothesis. For every fixed index $b$, `Whittaker.bruhatHeredity`
applied with `P.split.projection` and `P.half` gives a linear equivalence

$$
  \operatorname{Hom}_{U_M}(\pi_b,\chi_M)
  \simeq \operatorname{Hom}_U(I_P(\pi_b),\chi).
$$

Thus the space on the right is a line at $b_0$ by Levi multiplicity one.
If it were nonzero at another fixed index, the inverse equivalence would
give a second generic Levi member. Equality of the underlying Levi indices
implies equality in `FixedClass`.

The paired operator is $T_b=I_P(A_b)\circ R_b$. By the definition of
`Parabolic.map`, the first factor is the intertwining map of an equivalence
of induced representations. The helper `surjectiveEquiv` gives its
surjectivity. Since $R_{b_0}$ is surjective, so is $T_{b_0}$. With the given
admissibility and finite splittings, [operatorNonvanishing](OperatorNonvanishingProof.md)
now supplies a test $f_0$ with $O(f_0)\ne 0$. Only nonvanishing is used here.
The proof leaves the eigenvalue on the Whittaker line undetermined.

## Isolating the chosen component

By [leviIsolation](LeviIsolationProof.md), local trace independence and
coverage of the distinct characters `coord x` by the label products imply
linear independence of the functions $V_x$ given by `L.value x`. Write
$H_x$ for `D.arch x`. The helper `archIndependent` takes a relation
$\sum_x a_x H_x=0$. For each tuple $t$ of local tests,
`RealizesLevi` supplies a single archimedean test $t'$ realizing
$H_x(t')=V_x(t)$ simultaneously for all $x$.
Evaluation at $t'$ gives the same relation on the Levi products at $t$.
As $t$ varies, independence forces every $a_x$ to vanish.

Apply [restrictedComparison](RestrictedComparisonProof.md) at $x_0$ with
this independence, the restricted sum, simultaneous product formulas,
transfer existence and auxiliary nonvanishing. Rewriting the distinguished
pair as `indexedPair` leaves the nonvanishing condition at that place.
It holds because $n\ne 0$ and $n^{-1}O(f_0)\ne 0$. The comparison gives
$e\ne 0$ such that for every matching pair $(f,g)$,

$$
  m^{-1}S(g)=e\,\bigl(n^{-1}O(f)\bigr).
$$

Multiplying by $m\ne 0$ gives the connected relation
$S(g)=(m e n^{-1})O(f)$. Each index scales its entire distribution.
The global comparison and transfer hypotheses remain inputs, and the
argument ends before generic scalar removal.

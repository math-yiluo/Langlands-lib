# Principal Jacquet transfer from contracting rays

`mixedSourceRays` proves [MixedSourceRaysStatement](MixedSourceRays.md).
For each reflection-stable cut, the [one-cut descent](MixedSourceDescent.md)
compares tests written as finite sums of normalized cosets. The
[Jacquet comparison](MixedSourceJacquet.md) uses the actual lifts of Levi
tests at all sufficiently large common powers. The key step is to check
that those lifts have exactly the coset expansions required by descent.

## The two lift expansions

Write $i$ for the chart embedding, $r$ for its positive root, $K$ for
the ambient level and $J=i^{-1}(K)$ for the Levi level. Write $E_K(t)$
for the normalized coset supported on $Kt$, and similarly for $J$.
Given the compactness of $J$, the [deep coset formula](../../Representation/Jacquet/DeepCosets.md)
provides a finite set $S$ of points where the Levi test $\varphi$ is
nonzero and coefficients $c_h$. For the central element $a$ of the level
and $z=a^n$, the two identities needed at depth $n$ are

$$
\varphi=\sum_{h\in S}c_h E_J(h),\qquad
f_n=\sum_{h\in S}c_h\,r(zh)^{-1} E_K(i(zh)).
$$

`at_level` packages these identities with `OnRay` into an `Expansion`
once the preimage subgroup and the level in the deep coset formula agree.

* For an ordinary chart, `ordinaryExpansion` identifies the diagonal map
  with the subgroup inclusion. [Ordinary.Constant.root_eq](../Classification/LocalPrincipalRoots.md)
  identifies $r$ with the closed parabolic half modulus. Taking its
  inverse gives the weight of every translated summand.
* For the twisted chart, `cutExpansion` works first in matrix coordinates.
  Put $e=\mathtt{Y.target.symm}$, let $\mu$ be the given ambient Haar
  measure and let $K'$ be the matrix level. The lifted test uses the
  measure $e_*\mu$ and is pulled back along $e$. The level
  $K=e^{-1}(K')$ is compact by the homeomorphism. For a center $t$ and
  evaluation point $x$, membership of $e(x)e(t)^{-1}$ in $K'$ is
  equivalent to $xt^{-1}\in K$, and $(e_*\mu)(K')=\mu(K)$.
  [Invariance of the modular character](../../Representation/Aubert/General/RationalLeviUnimodularityReduction.md)
  gives equality of the right translation factors. Thus `change_coset`
  identifies the whole pulled-back density with $E_K(t)$. The diagonal
  identity identifies both the Levi preimage and the translated centers.
  `TraceCharts.cutRoot` gives the block half modulus, whose inverse is
  again the required weight.

## Simultaneous matching

`ofRows` retains the given ambient rows, so `Presents` is the supplied
`PresentsRows`. The Levi rows at each relevant Weyl label are precisely
the measured restrictions for that label. To apply `MixedSourceDescentStatement`,
the proof takes right invariance from `Rays` and obtains a nonarchimedean
structure on the twisted Levi by choosing a level for the zero tests.
`TraceCharts` supplies second countability of this Levi. The ordinary
Levis inherit second countability from the connected group. The first
conclusion of descent, applied to the restriction of the connected test,
gives `MatchesConstants` at every relevant label.

Now fix matching Levi tests $\varphi$ and $(\psi_j)_j$. `Rays` gives
one twisted level, an ordinary level for each $j$, and units $\chi_j$,
all fixed before choosing the power $n$. For every sufficiently large
$n$, use the chambers supplied at that power. The two expansions above,
row incidence and central deformation at $\chi_j^n$ give the second
conclusion of descent. On every ambient row the twisted lift matches

$$
\sum_j (\chi_j : \mathbb C)^n\,\operatorname{lift}_j(\psi_j,n).
$$

Coercion of units to complex numbers preserves powers. This proves
`DeepMatching` with the original levels and units. Applying
`MixedSourceJacquetStatement` to `Presents` and `DeepMatching` gives
`Jacquet`. The argument assumes the contracting rays and the descent,
coset and Jacquet comparison statements specified in the theorem.

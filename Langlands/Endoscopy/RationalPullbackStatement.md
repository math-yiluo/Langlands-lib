# Laws of the rational pullback and comparison on the quotient

`Langlands.Endoscopy.RationalPullback.RationalPullbackStatement` is the
conjunction of two proposition definitions, `PointwiseStatement` and
`L2ComparisonStatement`. This module states the laws. The pointwise source is
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
X.5.1, printed pp. 1203–1204, with the further discrete terms on pp. 1204–1205
(`moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`).
The quotient comparison is derived from the pointwise formula and the
Library's operator conventions.

## Pointwise statement

Use the [rational chart and functions](RationalPullback.md), with an arbitrary
group $G$, subgroup $\Gamma$, automorphism preserving $\Gamma$ in both directions,
and unitary character trivial on $\Gamma$. Write $R(x)\phi(g)=\phi(gx)$.
For every $d\in\Gamma$ and $a\in G$ the clauses are as follows.

* $T_d(a)=T_e(a)$ for every $e\in\Gamma$. Changing the rational choice
  from $d\theta$ to $e\theta$ changes the argument by left multiplication
  by $\theta^{-1}(e^{-1}d)\in\Gamma$.
* $T_d(xa\theta(y))\phi=\omega(y)R(x)T_d(a)R(y)\phi$ for all $x,y,\phi$.
  Here $xa\theta(y)$ is the coordinate of $x\gamma y$. In the argument of
  the pullback, $g$ becomes $gx$ and the result is multiplied on the right
  by $y$, which accounts for the factor $\omega(y)$.
* If $A\le Z(G)$ and $\phi$ transforms by the unitary character $\chi$ of
  $A$, then for $z\in A$ and $g\in G$,
  $$ (T_d(a)\phi)(\theta(z)g)=\chi(z)\omega(z)(T_d(a)\phi)(g). $$
  In fact $\theta(z)$ is central and the argument changes from $t$ to $zt$.
  Thus the transported character on $\theta(A)$ is
  $(\chi\,\omega|_A)\circ\theta^{-1}$. If $\theta(A)=A$, the statement also
  gives preservation of the $\chi$-space under the condition
  $\chi(\theta(z))=\chi(z)\omega(z)$ for every $z\in A$.
* With $\theta=1$ (identity automorphism) and $\omega=1$ the action at $a$
  is $R(a)$, for every rational choice.

For the split central group $A_G$ the stability equation is the convention
$\theta(\chi)=\chi\omega$ of X.5.1, p. 1204. In the normalization there,
$\chi_G$ is trivial on $A_{\widetilde G}=A_G^\theta$. This additional
triviality makes functions invariant in the fixed split direction, so their
values on norm-one representatives suffice when these represent the quotient
by that direction. The transport statement applies to such a supplied
character. It does not assert existence or uniqueness of $\chi_G$, a splitting
of the adelic group, or restriction of arbitrary $L^2$ classes to a subgroup.

## Comparison with the quotient operators

Let $G$ be a topological group and $\theta$ a continuous multiplicative
equivalence preserving $\Gamma$. Give $Q=\Gamma\backslash G$ a measurable
structure and measure $\nu$. Assume each $q\mapsto qx$ and the inverse
induced map $\bar\theta^{-1}$ preserve $\nu$, including measurability.
Let $v\in L^2(Q,\nu)$ and let the actual invariant function $\phi$ satisfy
$\bar\phi=v$ almost everywhere, where the bar means `onQuotient Γ` and
$v$ on the right denotes its chosen representative.

For trivial weight, `L2ComparisonStatement` identifies the descent of
$T_d(a)\phi$ almost everywhere with $R(a)I_\theta v$. With the Borel
measurable structure on $Q$ and a continuous unitary $\omega$ trivial on
$\Gamma$, the weighted comparison reads

$$ \overline{T_d(a)\phi}=R(a)I_\theta M_\omega v\qquad(\nu\text{-a.e.}). $$

Here $R$, $I_\theta$ and $M_\omega$ are respectively
`TraceFormula.quotientRightRegular`, `TraceFormula.twistOperator` and
`TraceFormula.quotientCharacterMultiplier`. The order follows by evaluating
$M_\omega v$ at $\bar\theta^{-1}(q a)$ and using rational independence.
Measure preservation allows pulling back representative equalities, as in
`quotientRightRegular_coeFn`, `twistOperator_coeFn` and
`quotientCharacterMultiplier_coeFn`. No common exceptional set over all
parameters is required. If a larger subgroup is used for $\Gamma$, the same
hypotheses, including triviality of the character there, are required anew.

## Scope of the discrete term

MW distinguishes the ordinary discrete automorphic spectrum from the discrete
part of the trace formula. The latter also has contributions from proper Levi
subgroups with regular twisted normalizers. Their action uses parabolic
spaces and a standard intertwining operator at zero (X.5.1, pp. 1204–1205).
For comparison, `TraceFormula.DiscreteTraceData.normOneTrace` in
`Langlands.TraceFormula.CyclicDiscreteTraceDistribution` sums over Levi and
regular Weyl data in a cyclic setting. The rational pullback describes the
pointwise action underlying the automorphic term only. No assertion of
spectral decomposition, trace class, a trace identity or stabilization is made.

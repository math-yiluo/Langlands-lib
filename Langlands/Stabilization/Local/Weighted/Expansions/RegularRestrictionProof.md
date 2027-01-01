# Restriction of weighted endoscopic integrals on strongly regular support

`regularRestriction` proves [RegularRestrictionStatement](RegularRestriction.md),
the reduction in Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, III.2.9, printed pp. 341–343. Write $X$ for the twisted
space, $M$ for its Levi, and $H,R$ for the corresponding model and Levi.
Write $r$ and $r_M$ for restriction of invariant tests from $H$ to $X$
and from $R$ to $M$. Their transposes act on distributions. The proof
works over a nonarchimedean local field of characteristic zero with the
Haar coordinates of the supplied comparison data.

## The matched weights

Fix a Levi datum and one of its elliptic ambient parameters. In the
notation of `CenterPresentation`, put $c_M=[M':M\cap M']$ and
$c_G=[G':G\cap G']$, where the letters now denote subgroups of the
presentation torus. The quotient map of II.1.12(1) is

$$
 \varphi\colon (M\cap M')/(G\cap G') \longrightarrow M'/G'.
$$

The product condition $(M\cap M')G'=M'$ gives surjectivity.
`endoscopicIndexLaws` gives $c_G=|\ker\varphi|c_M$ and, since the
ambient index is nonzero, the weight

$$
 i = c_M/c_G = |\ker\varphi|^{-1}.
$$

This is the normalization of II.1.12, printed pp. 229–231, in particular
(2) on p. 230. The prose following III.2.9(2) on p. 342 omits the inverse.
`factor` applies the reciprocal formula to the matrix indices on each
side. `weights` uses the supplied isomorphism of kernels to identify their
orders, hence also their reciprocals. This gives III.2.9(2) without
identifying the two presentation tori.

## Restriction of the endoscopic integral

For a stable geometric input $d$, `eval_individual` uses the extension
property of each stable row to evaluate the individual integral as the
sum in III.2.9(1), p. 342. Its term at $j$ is $i_j S_j(d,T_j(rf))$,
where $T_j$ is ambient transfer. For $d$ in `good`, `compare_individual`
reindexes the model sum by `ParameterRestriction.index`. The transfer
square replaces $T_j(rf)$ by the restriction of the corresponding model
transfer. The stable comparison then identifies the row value with the
model row evaluated on `push d` and that model transfer. Equality of the
weights gives equality of the two sums.

Let $I_X^E$ and $I_H^E$ denote the descended endoscopic integrals. For a
single Levi transfer, `single` applies `endoscopicIntegral_transfer` using
`ComparisonInputs.descends` and a tuple concentrated at the chosen Levi
index. `weightedFamilySum_single` reduces the transfer sum to that transfer
and the weighted sum to its individual integral.

The lemma `endoscopic` considers the linear map

$$
 r^*\circ I_X^E - I_H^E\circ r_M^*.
$$

On each Levi transfer of a good input, `ParameterRestriction.transfer`
identifies its image under $r_M^*$ with the model transfer of `push d`.
Applying `single` on both sides and comparing the individual sums places
this generator in the kernel. By `RegularRestriction.span` the kernel
contains `regularGeom L`, the distributions supported on finitely many
rational Levi orbits of strongly ambient-regular points. This proves
III.2.9(i) for linear combinations of transfers as well.

## Regular comparison on the twisted space

`sourceStabilityLaws` identifies measured agreement, with the dual Haar
line on Levi distributions and the Haar line on ambient tests, with
equality of distributions on the specified subspace. Given a regular
input $v$, `descend` lifts any invariant test on $X$ to $f$ on $H$ by
surjectivity of $r$. With $I_X,I_H$ the ordinary invariant integrals,

$$
 I_X^E(v)(rf) = I_H^E(r_M^*v)(f)
             = I_H(r_M^*v)(f) = I_X(v)(rf).
$$

The first equality is (i). Preservation of regular support by $r_M^*$
allows the model comparison in the second equality. The third is the
ordinary restriction hypothesis. Returning to measured agreement proves
III.2.9(ii), p. 343.

This implication only uses the restriction data and the regular identity
on the model. `HasRegularModel` supplies both, with trivial twists on $H$
and $R$ and trivial Weil class on $H$. Thus the untwisted assertion recalled
in III.1.1(1), printed p. 314, and the construction of the restriction data
remain hypotheses.

The source is `moeglin-waldspurger-2016-twisted-stabilization-1` (2016),
SHA-256 `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`.

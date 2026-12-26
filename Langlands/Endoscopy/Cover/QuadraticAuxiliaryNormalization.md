# Whittaker normalization and recovery of elliptic auxiliary data

Let $E=F[\sqrt d]$ be a quadratic field over a nontrivially normed field
of characteristic zero. Write $\kappa$ for its norm sign. Assume
`LocalClasses d`, let $u$ be a non-norm, and use a continuous auxiliary
cocycle $r$ on `Relative d u`. Write $\eta$ for `auxiliaryCharacter hr`,
its first coordinate on $E^\times$, and $\rho=\eta^{-1}$. Take continuous
χ-data and the a-datum parameter $s$. For a pinning parameter $t$,
absolute value $v$ and complex scalar $L$, define `auxiliaryWhittaker` by
$$
  W(y,\delta)=L^{-1}\Delta_0(y,\delta),
$$
using `auxiliaryDeltaZero`, with the full absolute discriminant term.

`auxiliaryDeltaZero_pin` uses the pullback point over $y$ supplied by the
root section and applies the pinning law for `pinnedRoot` there. Replacing
$t$ by $kt$ multiplies the pinned factor by $\kappa(k)$. Replacing $L$
simultaneously by $\kappa(a)L$ multiplies $W$ by $\kappa(k/a)$ since the
norm sign is its own inverse. This is `auxiliaryWhittaker_scale`.

When $L^2=\kappa(-1)$, `auxiliaryWhittaker_eq` gives the following formula
on every pair, including the zero values off the matching locus. Here
$z=y/\bar y$ and `factor` is the elliptic factor in trace coordinates.
$$
  W(y,\delta)=\kappa(t)L\,\rho(y)\,\operatorname{factor}(v,1,z,\delta).
$$
The proof applies `whittakerClassical_mul_rootFactor` to the pinned
comparison and uses the linear dependence of `factor` on its scalar.

`auxiliaryWhittaker_eq_iff` permits two sets of choices, including
different non-norm parameters, with the same $d$ and $v$. Under the
square relation for both scalars, equality of the two functions is
equivalent to equality of $\kappa(t)L$ and equality of $\eta$.
For necessity, evaluate at the embedded matrix of each regular $z$.
The trace factor is nonzero there. To separate the scalar and the
character in `auxiliaryScalar_ext`, choose a lift $x$ such that $x$ and
$x^2$ both project to regular points. Such a point comes from the Cayley
parameter $1$ if $d\ne-1$ and $2$ otherwise. Comparing at $x$ and $x^2$
determines the character at $x$, hence the scalar. For a singular lift
$y$, the lift $yx$ is regular, giving the remaining character values.

For a proper field and fixed $u$, `auxiliaryWhittaker_scale_iff` thus
identifies equality under the two rescalings with the conjunction of
$k/a\in N_{E/F}E^\times$ and conjugacy of the auxiliary embeddings by
the dual induced torus. This uses `weilMu_eq_iff_conjugate`.

These are consequences in the elliptic $\mathrm{SL}_2$ model of the
factors of Langlands–Shelstad, *On the definition of transfer factors*,
§§1.1 and 3.5, and the pinned and Whittaker comparisons in Kaletha,
*Covers of reductive groups and functoriality*, §4.5, Proposition 4.5.1
and Remark 4.5.2. The recovery criterion follows from the explicit
quadratic calculation above.

# From the Levi transfer row to the ambient weighted sum

`Langlands.Endoscopy.Weighted.Unramified.regularNormalization` proves
[`RegularNormalizationStatement`](RegularNormalization.md). The proof
compares the two normalizations for a given matching row and given values
of the ordinary weighted form. The geometric construction of these data
is outside this comparison.

## The moving determinant

For the integral matrix $\theta$ of size $n$, put
$G_i=\sum_{k=0}^{i-1}\theta^k$, with $G_0=0$. The geometric sum identity
$(1-\theta)G_i=1-\theta^i$ gives $(1-\theta)G_m=0$ since $\theta^m=1$.
The nonzero integer $\det(1-\theta)$ is cancellable. By
`Matrix.isRegular_of_isLeftRegular_det`, left multiplication by $1-\theta$
is therefore injective on integral matrices, so $G_m=0$. Now

$$
(1-\theta)\sum_{i=0}^{m-1}G_i
=\sum_{i=0}^{m-1}(1-\theta^i)=mI-G_m=mI.
$$

Taking determinants proves `movingDeterminant_dvd_pow`, namely
$\det(1-\theta)\mid m^n$ in $\mathbb Z$. The proof works also for $n=0$.

In `movingDeterminant`, the hypothesis that the residue characteristic
does not divide $m$ gives valuation one for $m$ by
`valuation_natCast_eq_one`. Thus $m$ is a unit in the valuation ring of
$F$. Mapping the divisibility into this ring shows that the determinant
is a divisor of a unit, hence a unit. The nonzero determinant embeds in
$F^\times$ since $F$ has characteristic zero. Its valuation is one, so
`residueNormalizedAbsoluteValue_unit` gives $d=|\det(1-\theta)|_F=1$.

## The component index

Write $Z=Z_G(x)$ for the full twisted centralizer. Since $Z$ is abelian
and $S\le Z$, every element of $S$ centralizes $Z$. By symmetry of
commutation, $Z\le Z_G(S)\le M$. Thus $M\cap Z=Z$. In `componentIndex`
this equality identifies the two arguments of `connected.relIndex`.
No finiteness assumption on the index is needed.

## Transposing the row

Write $E_i=A.\mathrm{eval}(i)$ and $E'_j=B.\mathrm{eval}(j)$. The lemma
[`OrbitalGerm.dualMap_eval`](OrbitalGermProof.md) applies the transfer
identity to representatives of all test classes and uses extensionality.
It gives $T^*E'_j$ as the linear combination of the $E_i$ with the
matching row as coefficients.

`regularRow` substitutes `leviRow` into this linear combination. For
$Z_r=Z_G(\delta_r)$ and $C_r=\mathrm{connected}(r)$, write $a_r$ for
`(connected r).relIndex` applied to $M\cap Z_r$. Each single coefficient
in the row contributes $(\sqrt d\,\Delta_r/a_r)E_{i_r}$. Linearity of
both the combination map and the ordinary form $R.r$ gives

$$
R.\mathrm{transferred}(T)(E'_j)
=\sum_r \frac{\sqrt d\,\Delta_r}{a_r}\,R.r(E_{i_r})
=\sum_r \frac{\Delta_r J_r}{\operatorname{relIndex}(C_r,Z_r)}.
$$

The last step uses $d=1$, the supplied evaluations $R.r(E_{i_r})=J_r$,
and the component comparison for each $r$. Moving $J_r$ into the numerator
uses `div_mul_eq_mul_div`, which also holds for a zero denominator in Lean.
The sum runs over the original representatives throughout the expansion,
so repeated indices contribute additively and the empty family gives zero.

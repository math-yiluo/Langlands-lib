# Proof of the final weighted sum

`descentFinal` proves `DescentFinalStatement`. First take a class at the
given parameter with nonzero coefficient. Its fibre is inhabited, and
support gives the outside condition for a point in it. The representative
of the same double class remains in the fibre. Thus the finite image of
the representative set contains the support in the parameter fibre.
Conversely each selected label has this parameter. Applying
`finsum_mem_eq_sum_of_subset` gives the distribution identity even if the
whole fibre of the parameter is infinite. In the absence of a rational
stable class, any selected representative would give a preimage under
\(\chi\), so the finite sum is empty.

At a selected point $d$, write $C=\mathrm{label}(d)$. The outside
condition holds throughout its conjugacy fibre by comparison with
`MeetsLevels`. This supplies the coverage needed in
`DescentConjugacyStatement`. Put $s_C=|\mathrm{label}^{-1}(C)|$,
$k_d=\mathrm{rationalIndex}(d)$ and $n=|\mathrm{fix}(p)|$. Then
$s_C k_d=n$. The chamber stabilizer is finite and contains the identity,
so $n$ and hence $k_d$ are nonzero.

Write $m_d$ for the index of `(Y.m d).G` in `(Y.m d).I`. By injectivity
and the specified range of `L.i d`, `Subgroup.index_map_of_injective`
gives $m_d k_d$ for the index in `Rational.Formula`. Let $u_d(W)$
denote the common character factor times the unipotent evaluation.
Intersect the eventual formulas for the finitely many representatives.
For every sufficiently large auxiliary set $W$ this gives

$$
a_d(W)=m_d^{-1}u_d(W)
=k_d(m_d k_d)^{-1}u_d(W)=k_d\,\mathrm{coeff}(C)(f),
$$

where $a_d(W)$ is `Z.contribution W d`. The cancellation uses only
$k_d\ne 0$.

`sum_classes` groups terms by their label. For each label in the image,
$s_C a_d(W)=n\,\mathrm{coeff}(C)(f)$ throughout its nonempty fibre.
Sum over that fibre and cancel $s_C$. Summing over the image and dividing
by $n$ gives the invariant evaluation. If the comparison of VII.8.3(1)
also holds eventually, a single auxiliary set where both equalities hold
identifies the normalized local sum with this evaluation.

The calculation follows Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 2, VII.8.4, pp. 919–922. The geometric and
coefficient hypotheses and the three component and conjugacy statements
are premises of the result.

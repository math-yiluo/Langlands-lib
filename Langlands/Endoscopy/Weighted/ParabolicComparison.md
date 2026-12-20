# Two projections of the parabolic measure

`ParabolicComparisonStatement` states a measure form of the unipotent
substitution following (6.2) in Arthur, *The local behaviour of weighted
orbital integrals*, pp. 251–252. It is designed for comparing the charts
of (4.1)–(4.3), pp. 240–241 in the weighted orbital integral of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.5, pp. 194–196. The statement uses the conventions of
`SimultaneousTransfer.ParabolicChart` on twisted spaces. It assumes
Iwasawa integration and the commutator Jacobian. It does not prove these
hypotheses or the comparison.

## Measures and maps

`ParabolicMeasures` fixes Haar measures on $G,M$ and compatible quotient
measures $ν_H,ν_A$ for subgroups $H,A$ identified via the inclusion
$i$ of the Levi. The subgroup measures correspond under this
isomorphism. Let $p$ be a Levi point with $A$ fixing $p$ and $H$ fixing
its image $j(p)$. Write $s=(Am,u,k)$ in the product space
$A\backslash M\times U\times K$ with measure $σ=ν_A\otimes du\otimes dk$.
For $y=m^{-1}pm$, write $u^{-1}j(y)u=j(y)n_y(u)$. The two maps are

* `quotient` sends $s$ to $H i(m)uk$.
* `change` sends $s$ to $(Am,n_y(u),k)$.

Both maps are continuous. For the second, the closed embedding
$(y,n)\mapsto j(y)n$ recovers the two coordinates continuously from
$u^{-1}j(y)u$. The orbit at `quotient` is `point` at `change`, namely
$k^{-1}j(y)n_y(u)k$, by `ParabolicChart.conj_iuk`.

## Normalization

The map `quotient` takes $aσ$ to $aν_H$ by
`ParabolicChart.quotientMeasure`. The map `change` takes $aσ$ to $σ$,
since `Jacobian` requires the image of $du$ at each $Am$ to be $a^{-1}du$
for a common $a>0$. Integrating the fiber identity gives the assertion.
The compact coordinate can now be dropped, leaving `marginal`, the
measure $dk(K)(ν_A\otimes du)$. This keeps the split between $du$ and
$dk$ arbitrary under the given Iwasawa convention.

For any measure preserving $f$ from this marginal to $(Z,μ)$, `pair`
sends $s$ to $(H i(m)uk,f(Am,n_y(u)))$. Its image measure from $aσ$
has marginals $aν_H$ and $μ$, as required by `Joint`. Keeping the map
explicit allows chart identities on representatives to pass to measurable
almost everywhere statements for the joint measure. The scalar $a$ is
only the commutator Jacobian. A common first marginal across parabolics
requires checking the normalizations across those parabolics separately.

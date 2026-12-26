# The twisted power basis and the unitary slice calculation

`Langlands.Endoscopy.UnitaryRegular.unitaryPowerSlices` proves
`UnitaryPowerSlicesStatement` for the regular orbit calculation in
[AGIKMS v3](https://arxiv.org/abs/2410.13504v3), Appendix D.4,
pp. 188–189.

Let $J$ be the signed antidiagonal. Iteration of $x^*J=-Jx$ gives
$(x^*)^jJ=J(-x)^j$. For even $j$ the chosen generator $\tau$ satisfies
$\overline\tau=-\tau$. For odd $j$ the sign already comes from the
power. Thus every $u_jx^j$ lies in the unitary Lie algebra and commutes
with $x$.

In size zero the family is empty and the ambient matrix space is zero.
In positive size the first $n$ powers of $x$ are independent over $E$
by `nilpotentPowers`. Multiplication by the nonzero $u_j$ preserves
independence and restriction of scalars gives independence over $F$.
The kernel of the commutator map on the Lie algebra has dimension at
most the $E$-dimension of the full matrix centralizer, by
`UnitaryRegularRank.ker_le`. The latter dimension is $n$ by
`NilpotentString.full`. The span of the $n$ weighted powers lies in the
image of this kernel in the matrix space, so equality follows by dimension.

Apply `matrixPowerSlices` with the spectral norm, using `unitaryAction`
for the topology and `unitaryOrbit` for conjugacy to square multiples.
The commutator and half-trace separation lemmas in `NilConvergence`
give the two remaining Lie algebra conditions. The sum of the doubled
degrees $2j$ is $n(n-1)$ by induction.

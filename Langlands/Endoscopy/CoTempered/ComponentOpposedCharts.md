# Normalizations at the identity cell

The following internal calculation is used to compare standard and opposite
induction in the setting of AGIKMS, Appendix B, Theorem B.2.3(5). It applies
to a pair of [induction charts](ComponentTransfer.md) satisfying the explicit
conditions in `InductionChart.Opposed`.

Write $P$ for the standard parabolic, $Q$ for the opposite one, $N$ for the
standard radical, and $i,p$ for the two projections to the common Levi
coordinates. Assume $P=(P\cap Q)\ltimes N$ with continuous projection and
closed radical. Assume $i$ kills $N$ and agrees with $p$ on $P\cap Q$.
The standard character $\chi_I$ pulled back by $i$ must be the positive
half-modulus of conjugation on $N$, and $\chi_O=\chi_I^{-1}$.
With a continuous splitting of $i$, both characters are positive and smooth.
The proof uses the equality of the kernels of a positive character and its
positive square root.

Let $N\le R\le P$ be closed and $M\le R\cap Q$. In the locally compact
second countable nonarchimedean setting of `relativeCharacter_eq_half_sq`,
restriction of the semidirect decomposition gives
$R=(R\cap Q)\ltimes N$. The [semidirect product formula](../../Representation/Aubert/General/SemidirectRestriction.md)
for conjugation moduli and cancellation of the factor for $R\cap Q$ give

$$
 \Delta_{R,Q}(m)=\operatorname{mod}_N(m)=\chi_I(i(m))^2,\qquad m\in M,
$$

where $\Delta_{R,Q}$ is the [relative character](ComponentRelativeCharacter.md).
Consequently `InductionChart.Opposed.convert` gives

$$
 \Delta_{R,Q}(m)\,\chi_O(p(m))=\chi_I(i(m)).
$$

In particular, this conversion uses the full relative Haar factor even
though the inducing characters use half-moduli.

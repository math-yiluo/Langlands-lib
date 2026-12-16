# Directional limits of type A chamber sums

Let $I$ be a finite index set, $z:I\to\mathbb C$ injective, and prescribe
complex numbers $a_{ij}$. Suppose that $w_{ij}(t)$ equals one at $t=0$
and has complex derivative $a_{ij}$ there (`Chambers.HasPairDeriv`).
Then `Chambers.chamberSum_limits` proves the existence of a common limit

$$
\lim_{t\to 0,\ t\ne0}\operatorname{chamberSum}(tz,w(t),I)
$$

for every such family with these derivatives. The direction $z$ is fixed.
This result provides the analytic step for taking directional limits of the
product families in Mezo, *Comparisons of general linear groups and their
metaplectic coverings II*, §3, Lemma 3.2, p. 531. The chamber denominators
come from the type A form of the family sum in Arthur, *The local behaviour
of weighted orbital integrals*, §5, (5.1), p. 244.

## Proof

An ordered pair occurs at most once in each numerator. The recursive proof
of `chamberSum_interpolate` expresses the sum as the combination of two sums
in which a given pair factor $w$ is replaced by one or zero, respectively,
with coefficients $w$ and $1-w$. The recursive tail also gives the scaling
law `chamberSum_scale` with denominator $t^{|I|-1}$ for nonempty $I$.

If all factors outside a set $S$ are one and the sum is nonzero, then
$|S|+1\geq |I|$. Indeed for nonempty $I$, fix $i\in I$. The map sending a
function on $I$ to its differences along $S$ and its value at $i$ is
injective. A nonconstant kernel element would separate the blocks, forcing
the chamber sum to vanish by `chamberSum_zero_of_separation`. This proves
`card_le_of_chamberSum_ne_zero` by a dimension count.

The final induction fixes a set $S$ of pairs with factor zero, a disjoint
set of variable pairs, and sets all remaining factors to one. Multiply the
chamber sum by $t^{|S|}$. With no variable pairs, the dimension bound
and the scaling law give convergence. Interpolating one variable pair
adds that pair to $S$ in the zero branch. The extra power of $t$ leaves
$(1-w(t))/t$ as the coefficient, which tends to the negative derivative.
The coefficient in the other branch tends to one. Starting with $S$ empty
gives the asserted common limit.

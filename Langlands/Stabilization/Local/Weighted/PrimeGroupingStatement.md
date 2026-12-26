# Grouping prime coefficients into Arthur weights

`PrimeGroupingLaws` supplies the uncorrected weight identity used
in the product calculation of Mœglin–Waldspurger, *Stabilisation de
la formule des traces tordue*, vol. 1, II.1.5, pp. 194–195. The
heights and volumes in the geometric application are those of
II.1.2, pp. 185–189.

Let $R$ be a root set, $a$ a Levi space and $v$ a smooth chamber
family on $a$. For every Levi space $L$ in `leviSpaces R a`, the
number at zero of the induced family satisfies

$$
 [\operatorname{ind}_a^L v]_L
   = \sum_{Q:\,\mathfrak a_Q=L} v'_Q(0).
$$

Here $L$ denotes the split space, contained in $a$. The induced
family is evaluated using any extending chamber and extension of
parameters by orthogonal projection. The limits in `familyZeroValue`
and `comparisonPrime` use the regular sets for their respective
denominators at the imaginary parameter $i\Lambda$.

Now fix `ArthurData`, a rational point $g$ and vectors $H_P\in a$
for the chambers. Suppose $H_P$ is the lift of the relative height
of $g$ plus a vector independent of $P$. For each $L\ne a$, assume
that projecting $H_P$ to $L$ gives the lifted height for the larger
Levi at $S$, up to a common translation in $L$, whenever $S$ is a
chamber of $L$ and $S\subseteq P$ as positive root sets. The
translation may depend on $L$ and $g$.

Then $v_P(i\Lambda)=\exp(-i\Lambda(H_P))$ is a family and the right
side of the formula equals `X.weight L g` for every $L$. This is
the Euclidean volume of the hull of the **negative** relative
heights, embedded into the complex numbers. The height projection
compatibility is an explicit hypothesis.

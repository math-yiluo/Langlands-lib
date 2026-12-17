# Clearing products on the ordered chamber

For functions $P,f$ of $b$ complex coordinates, `AdmitsGapClearing P f`
requires a numerator $R$ analytic at each point of the chamber
$\Re s_1\ge\cdots\ge\Re s_b$. On the part of this chamber where
$|\Re s_i|\le T$ for all $i$, it must satisfy
$|R(s)|\le A(1+\|s\|)^N$ with constants allowed to depend on $T$.
The equation $R(s)=P(s)f(s)$ is imposed for $\Re(s_i-s_j)>a$ for
all $i<j$, for some common threshold $a$. This permits using an initial
function whose values outside its convergence region carry no information.

`inversionProductSpan L w` is the complex span of the products
$$
\prod_{i<j,\ w(j)<w(i)} f_{ij}(s_i-s_j)
$$
where `HasPairClearing` holds for each factor with condition $L(i)=L(j)$.
`admitsGapClearing_of_mem_inversionProductSpan` proves that every element
admits the clearing
$$
P(s)=\prod_{i<j,\ w(j)<w(i),\ L(i)=L(j)} (s_i-s_j-1).
$$
This is the polynomial of `dominantInversions` in the inversion residue
formula. Membership of particular intertwining coefficients in the span
is a separate hypothesis.

The proof pulls back the one-variable numerator along the linear difference
map. The image has real part in $[0,2T]$, and
$1+|\Im(s_i-s_j)|\le 2(1+\|s\|)$. The product rule multiplies the
clearing factors and adds the growth exponents. The finite product of
the conditional factors simplifies by filtering the inversions by label
equality. Finally a fixed clearing is preserved by addition and scalar
multiplication, taking maxima of thresholds and exponents for sums.

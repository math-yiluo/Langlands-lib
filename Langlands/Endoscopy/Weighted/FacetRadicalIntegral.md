# Integration along the radical in facet coordinates

Waldspurger, *Endoscopie et changement de caractéristique. Intégrales
orbitales pondérées*, §5.3, p. 1791, integrates an inflated test along a
unipotent Lie algebra just before (9). `Facet.RadicalIntegralStatement`
expresses this step for two charts and calculates the lattice mass that
enters the factor $c_2$.

## Coordinates and reduction

Write $j_*$ for the Lie map of $j$ from the smaller chart on $S$ into
the ambient chart on $R$. Assume `Chart.Coordinates.Restricts`, so that
$j_*$ keeps the toral coordinates and extends root coordinates by zero,
with the corresponding compatibility on lattices and on leading terms.
Take a rational cocharacter $\nu$ in the apartment with character pairing
$w$ as in `Chart.InApartment`. Its pairing vanishes on $S$. Write $U$ for
`C.radicalLie ν`, the image of the Lie algebra of its dynamic unipotent
radical in the ambient Lie algebra. Write $L_q$ and $M_q$ for the two
lattices at a common position $v$ and depth $q$, and $U_q=U\cap L_q$.

The ambient leading map at each rational depth $q$ has image the finite
common grade `t.grade v q`. At the chosen depth $d$ the corresponding
hypothesis in the smaller chart uses `s.grade v d`. Write $B_q$ for
`t.radical w v q`, the subgroup of the ambient grade with zero toral
part and root coordinates supported on positive weights.
`Transport.radicalAverage` sends a complex test $\varphi$ to

$$
  \psi(z)=|B_d|^{-1}\sum_{b\in B_d}\varphi(\iota(z)+b),
$$

where $\iota$ preserves the toral part and extends the roots by zero.
The definition assigns zero if the extended tuple lies outside the
ambient grade. Under the stated hypotheses a lift of $z$ in $M_d$ and
compatibility of leading terms put $\iota(z)$ in that grade.

## Lattice mass and integral

Suppose $e$ is a positive integer and $d$, the values $v(a)$ on ambient
roots and all finite valuations of ambient root coordinates of rational
vectors lie in $e^{-1}\mathbb Z$. Normalize additive Haar measure $dN$ on
$U$ by $\operatorname{vol}(U_0)=1$. Set

$$
  c=\prod_{0\le n<|ed|}|B_{\min(d,0)+n/e}|,
  \qquad r=\begin{cases}c&d\le0,\\c^{-1}&d>0.\end{cases}
$$

Here $n$ runs over integers. `Transport.radicalRatio` uses the absolute
numerator of $ed$, an integer by the grid assumption. Each factor is
intended to count the cosets at one step of the radical filtration. As in
`RadicalGrade`, the product corrects the sum printed in §4.1, p. 1776.
At depth zero it is the empty product, giving mass one.

The statement gives $\operatorname{vol}(U_d)=r$ and the equivalence

$$
  j_*Y+N\in L_d \quad\Longleftrightarrow\quad Y\in M_d\ \text{and}\ N\in U_d
$$

for every rational $Y$ in the smaller Lie algebra and $N\in U$.
For every $Y$ and $\varphi$ it asserts integrability and the identity

$$
  \int_U \operatorname{rea}(\varphi)(j_*Y+N)\,dN
  = r\,\operatorname{rea}_M(\psi)(Y).
$$

Both inflations use leading reduction on the respective depth lattices
and vanish off them. The finite average and mass formula depend only on
the grade data, position, depth, grid, inclusion of root sets and pairing.

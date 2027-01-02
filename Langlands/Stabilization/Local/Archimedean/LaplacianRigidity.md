# The commutator with the torus Laplacian

`LaplacianRigidityStatement` isolates the last implication in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, IX.2.5 (4)–(8), pp. 1018–1019. A finite order matrix of differential operators that commutes with the scalar Laplacian and whose coefficients decay along a chamber direction is zero under the chart hypotheses below. This is a derived form of their argument using one direction throughout.

## Normal order

Choose a unit vector in the interior of the chamber used for IX.1.3(ii). Complete it to an orthonormal basis. Write the Laplacian as $d^2+P$ with $d$ the first partial and $P$ the transverse Laplacian. In `LaplacianChart O`, `O` is the ring of operators, possibly matrices. Grouping the usual finite expansion by the number of copies of $d$ on the right gives

$$A = \sum_m B_m d^m.$$

`coeff A m` is the transverse operator $B_m$ with coefficients in normal order. The additive group `V` holds these operators. `finiteOrder` and `unique` express finiteness and uniqueness. Right multiplication by $d$ shifts degrees. Commuting $d$ past a coefficient differentiates it by `D`. Since $P$ commutes with $d$ and uses transverse derivatives only, the coefficient of $[P,A]$ in degree $m$ vanishes if $B_m=0$. These three rules are `shift`, `leibniz`, and `preserve`. The chart requires them for the given representation of the ring.

## Rays

`R` indexes the scalar entries of the transverse symbols together with initial points on the regular torus. Their evaluations at parameter zero separate the symbols. `along` is differentiation along the exponential translate in the chosen direction for all sufficiently large real parameters. `clear` is the part of regular rationality needed along this translate. A denominator nonzero at the initial point clears each scalar entry to a real analytic function of the parameter, with the identity required at zero and on a tail. For torus rational functions the cleared numerator is a finite sum of exponentials. This formulation permits intermediate singular points. The chart and `Decays` supply the representation and analytic hypotheses explicitly. The statement does not construct them from the root datum.

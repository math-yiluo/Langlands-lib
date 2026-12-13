# Growth on the closed chamber

For a minimal parabolic pair in a group of inner type, `ParabolicPair.growthCriterion`
proves `CoefficientExpansion.GrowthCriterion` for a centre-finite, compact-bifinite
function with a chamber expansion and finite leading exponents. This is the growth
part of the asymptotic analysis of Casselman and Miličić (1982), §7. The proof
uses the joint face expansions and interpolation to make the estimate uniform.

Write \(L\) for the coordinates consisting of a basis expansion on the split centre
and the negatives of the simple roots. The weight `logarithmicChamberGrowthWeight`
is \((1+\|LH\|)^d\exp(\eta H)\), with the sup norm on the full coordinate space.
Suppose \(\Re\nu-\rho\leq\eta\) on the closed chamber for every leading exponent.
This inequality extends to every exponent by the order on root shifts.

For fixed compact factors, `exists_logarithmicChamberGrowthBound` uses a local
expansion near each face of the cube of exponentiated negative simple roots.
An active coordinate corresponds to a vanishing cube coordinate. Split \(H\)
into the direction containing all central and active coordinates and the offset
containing the complementary ones. The direction is still in the chamber and
its coordinate norm is at most that of \(H\). Support containment transfers the
exponent inequality to the joint series. On a small compact set of offsets,
`LogarithmicPolynomialGrowth` gives the polynomial estimate of degree
`E.degreeBound` by interpolation, and the offset contributes a bounded exponential
factor. Compactness of the cube combines these estimates, including points where
some simple roots of \(H\) vanish.

The finite-dimensional space of compact translates bounds all evaluations by
a constant times a finite sum of fixed translates, as in `ShiftedChamberGrowth`.
The inverse of the coordinate map followed by inclusion into the symmetric
Lie algebra is injective, so `exists_norm_le_mul_cartanLength_exp` compares the
coordinate norm with Cartan length. Summing the estimates and enlarging the
constant gives the required bound with the same polynomial degree. The converse
is the affine-ray comparison in `ChamberGrowthNecessity`.

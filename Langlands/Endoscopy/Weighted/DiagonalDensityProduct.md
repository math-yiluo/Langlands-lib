# Product of ambient discriminant half-densities

The counting formula for a product of chamber cells contains a common
factor from the ambient Lie discriminants. It can be computed before any
summation over classes or lattice points.

Write $q$ for the cardinality of the ground residue field. `DensityAt q n d`
means $d>0$ and $d^2 q^n=1$. Multiplication adds exponents, and when
$n=2s$, positivity selects the sign in $q^s d=1$.
`LocalLieFamily.densityAt` applies the square formula for the local
half-density. A valuation $n$ at a place with residue cardinality $q^f$
contributes exponent $fn$ over the ground field.

Consider a diagonal model with sections of scale $m$, a nonzero ambient
discriminant on the first chart, and a represented regular parameter at
the marked place. Use a transverse tuple and the auxiliary local inputs
of `DiagonalPlaceFactors` to form the list of factors. For the marked
place, `retainedOrder_eq` and `retainedOrder_ideal` identify the toral
product valuation with its principal order. At each exceptional place the
branch represents the local parameter, so the polynomial evaluation of
the ambient discriminant gives the toral product. The comparison with
the principal order then follows from `ClosedBranch.value_eq`. The
additional split branch has unit discriminant by the constant term of
its series and contributes exponent zero.

Let $D_0$ be the product of the retained half-density and the original
factors on this list, and $d$ the projection degree. Applying
`BranchList.totalOrder`, `BranchList.original_density` gives
$D_0>0$ and $D_0^2 q^{m d |D.I|}=1$. For even $m$,
`BranchList.original_normalization` therefore gives

$$q^{(m/2)d |D.I|} D_0=1.$$

# Proof of interpolation on rational unipotent labels

Theorem `unipotentInterpolation` gives a finite interpolation criterion
for the independence argument in Arthur, *A measure on the unipotent
variety*, Theorem 8.1. Write $I_b$ for the orbital integral with the
chosen measure, $r_b$ for its nonzero ratio and $u_b$ for the tagged
unipotent factor class. A single test $f$ realizes $I_b(f)=c_b$ for all
$b$ precisely when

$$u_b=u_{b'} \quad\Longrightarrow\quad c_b/r_b=c_{b'}/r_{b'}.$$

For a finite independent family of linear forms $L_i$ on a complex
vector space, `eval_surjective` shows that the map
$x\mapsto (L_i(x))_i$ is onto. Indeed, a linear form on the finite
coordinate space that annihilates the image gives a relation on the
$L_i$. Its coefficients are the values on the standard basis vectors.
Independence makes all these coefficients zero, so the dual map is
injective, as required.

`DistributionBasis.independent_invariantUnip` places all unipotent
indices in one part using uniqueness of the unipotent part, treating
the empty family separately. The indices then give an injection into
the index set of the basis of that part. Restriction of this basis
and inclusion of the subspace into the space of linear forms preserve
linear independence.

By `unipotentClass`, two of the given lifts have the same orbital label
exactly when their tagged unipotent factors agree. By the ratio formula
of Arthur, *A stable trace formula I*, (1.4), division by the ratio
recovers evaluation at the basis label. Thus repeated labels impose
the stated equalities. Conversely, choose one lift for each index in
the finite image of the label map. Apply surjectivity to the restricted
independent family with prescribed values divided by the chosen ratios.
Compatibility gives the required values on every lift.

Finally, suppose the factor classes are distinct and functions $J_b$ on
a set $X$ match the integrals simultaneously. For each $b$, prescribe
the integral at $b$ to be $1$ and all others to be $0$. At a point of
$X$ matching that test, the relation $\sum_i a_i J_i=0$ gives $a_b=0$.
Varying $b$ proves linear independence.

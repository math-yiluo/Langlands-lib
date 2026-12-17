# Scalar square roots on the exceptional finite places

Let $S$ be a finite set of finite places of $\mathbb Q$, $e$ its projector,
and $N$ divisible by twice `framePlaceModulus S`, so $N=2K$ with $K$
divisible by every prime in $S$. For a finite adele $r$ with
$r-1\in 2N\widehat{\mathbb Z}$, `exists_frameScalarRoot` produces a unit
$u$ satisfying
$$
u^2=1+e(r-1),\qquad u-1,\ u^{-1}-1\in N\widehat{\mathbb Z}.
$$
This lifts a projected scalar multiplier to a scalar similitude.

The argument uses `IsSeparatedCompactFiltration.fixedPoint` and
`exists_inv_correction`. The filtration `frameScalarFiltration` consists
of the subgroups $eK^n\widehat{\mathbb Z}$. Compactness of the integral
adeles and convergence of $eK^n$ to zero give separation by the tube lemma.
Write $r-1=2Nq$ with $q$ integral. On $e\widehat{\mathbb Z}$ the function
$x\mapsto eq-Kx^2$ sends differences in the $n$th subgroup into the next
one, by factoring the difference of squares. Its fixed point gives
$u=1+Nx$, which squares to the required scalar. Multiplication by $Nx$
also advances the filtration, so the inverse correction is integral.
The identity $u^{-1}-1=-(u-1)u^{-1}$ gives its congruence. The calculation
works at the prime two because it uses the half level $K$ in the filtration.

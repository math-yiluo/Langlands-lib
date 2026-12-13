# Leading quadratic stationary phase

`Langlands.Analysis.quadraticStationaryPhase` proves
`Langlands.Analysis.QuadraticStationaryPhaseStatement` for a symmetric
nondegenerate real bilinear form $B$ on a finite-dimensional real normed
space $E$ with additive Haar measure $\mu$. The proof combines Sylvester's
law of inertia, uniqueness of Haar measure up to scale and the Fourier
limit in `Langlands.Analysis.QuadraticFourierLimit`.

`QuadraticPhase.coordinates` applies
`QuadraticMap.associated_left_inverse` to identify the bilinear form
associated to $x\mapsto B(x,x)$ with $B$. Nondegeneracy then allows
`QuadraticForm.equivalent_one_neg_one_weighted_sum_squared` to give a
continuous linear change of coordinates $e$ to Euclidean space with
$B(x,x)=\sum_j w_j(e x)_j^2$ and $w_j\in\{-1,1\}$. Thus
$\exp(iB(x,x))=K_b(e x)$ for `QuadraticPhase.kernel` with $b_j=-i w_j$.

`QuadraticPhase.integral_coordinates` writes $e_*\mu=d\,dz$ for Euclidean
volume $dz$, using `Measure.isAddLeftInvariant_eq_smul` and positivity of
`Measure.addHaarScalarFactor`. Pullback by $e^{-1}$ preserves smoothness
and compact support, commutes with real dilation and preserves the value
at zero. Applying `QuadraticPhase.diagonal_limit` to $a\circ e^{-1}$ gives
$$
 \lim_{s\downarrow0}\int_E e^{i B(x,x)}a(sx)\,d\mu(x)
 = \left(d\prod_j (\pi/b_j)^{1/2}\right)a(0).
$$
The coefficient is chosen before the amplitude. It is nonzero by positivity
of $d$ and `QuadraticPhase.factor_ne`, including in dimension zero where
the product is empty. The proof allows both signs among the $w_j$.

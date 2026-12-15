# Weak coinvariant inequalities for translation to the closed chamber

Let the regular source parameter be $\lambda+\mu$, with positive system
$\Delta$, and suppose that $\lambda$ is dominant and $\lambda-\rho$ is
analytically integral. Consider the translation by a finite-dimensional
factor with the weight data of `FiniteDimensionalCartanTraceData` at
$-\mu$. The source module is admissible and finitely generated and has
`HasDominantJacquetDirections` at $\lambda+\mu$. Both the source and the
translated module are assumed to have their specified scalar central actions
in the weak inequality theorem.

The proof combines the coinvariant argument of `WeakCoinvariantTranslation`
with the direction estimate of `FullSliceFundamentalSeries`. The latter
estimate holds for the actual source weights and all dominant integral forms
simultaneously. This permits evaluation on the whole closed positive chamber
of a minimal parabolic in any split rank.

## Identifying the parameter on the translated quotient

Fix a nonzero split direction $a$ in this chamber. `exists_parameter`
realizes the translated quotient eigenvalue on a complex Cartan containing
$a$, as the evaluation of a normalized parameter $\Lambda$ plus the
half sum for the chosen chamber. The latter contributes $\rho_P(a)$.
Pull back the weight functional across the generalized eigenspace projection
and extract a nonzero component of maximal grade on the tensor factor.
If its finite weight is $\xi$, the resulting source functional has normalized
parameter $\Gamma=\Lambda-\xi$. The central action identifies the parameter
character of $\Gamma$ with that of $\lambda+\mu$.

Use the identification $\tau$ supplied by the source direction estimate.
It carries $\lambda+\mu$ to $\Gamma$ and transports a basis of finite
weights to the chosen Cartan. This works in every carrier universe by
changing coordinates on a finite-dimensional vector space. A nonzero
coordinate of a vector of weight $\xi$ in the transported basis gives
$\xi=\tau(\eta_k)$ for a weight $\eta_k$ of the finite factor. Consequently
$\Lambda=\tau(\lambda+\mu+\eta_k)$. Preservation of parameter characters
and `eq_lowest_of_tensorCentralCharacter_eq` force $k$ to be the lowest
index. Thus $\Lambda=\tau(\lambda)$.

## Positivity and unitarity

The form $2\lambda=2(\lambda-\rho)+2\rho$ is dominant and analytically
integral. Apply the source estimate to this form and divide by two to get
$\operatorname{Re}\Lambda(a)\ge 0$. The unnormalized eigenvalue therefore
has real part at least $\rho_P(a)$, which is `HasWeakCoinvariantsAt`.

For an irreducible translation on a full norm-one slice, the specified
central action follows from the one-dimensional lowest weight space and
positive root shifts. The weak bound for a minimal parabolic and
`isUnitarizable_of_weakCoinvariantsAt` give an invariant positive form.
The direction estimate on the source passes through module equivalences by
pullback of functionals, so one can apply it after globalization.

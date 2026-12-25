# A limiting norm on the smooth dual

`Langlands.Endoscopy.Classification.temperedForms` proves `TemperedFormsStatement`. The main argument is `TemperedForms.of_tempered`.

## Uniform estimates and polarization

For an irreducible action and a linear map $T$ into functions, suppose the $L^p$ norms of $Tx$ are finite and invariant under the action for each $p>2$. The orbit of any nonzero vector spans. Induction on the span using homogeneity and the triangle inequality therefore gives
$$\|Ty\|_p \le C(x,y)\|Tx\|_p \qquad (p>2,\ x\ne0)$$
with a constant independent of $p$. Given a reference vector with strictly positive norms, `nonempty_lpLimitNorm` supplies a norm from the ratios with that reference vector as $p$ tends to $2$ along the indicated ultrafilter. The norm obeys the parallelogram identity. Use `InnerProductSpace.ofNorm` and complex polarization to get an invariant positive definite Hermitian form, since invariance passes to the limit by uniqueness.

## Coefficients on the quotient

Take a nonzero vector $v$ in the original representation. An open subgroup $K$ fixes $v$. Write $Q=G/Z(G)$ and let $J$ be the image of $K$ in $Q$. For each left coset in the discrete space $Q/J$ choose a representative in $G$. Evaluating $\ell(\rho(g)v)$ at the chosen representative of $qJ$ defines $T\ell(q)$ linearly in the smooth functional $\ell$. It is continuous as a function of $q$. Since $K$ fixes $v$ and the center acts by a unitary character, its absolute value is exactly `coefficientNorm` at $q$. Thus it has the required integrability. A smooth functional detecting $v$ exists by compact open duality and van Dantzig's theorem. Its image has positive norm for every $p>2$, since a continuous function vanishing almost everywhere for Haar measure vanishes everywhere.

On the smooth dual the action of $g$ changes the absolute value by **left** translation by $g^{-1}$ on $Q$. Left Haar invariance therefore gives precisely the equality of norms required above. The smooth dual is irreducible by admissibility and irreducibility of the original action. Apply the limiting argument to it, pass to its smooth dual using `isUnitarizable_smoothContragredient_of_admissible`, and pull the form back along the injective smooth bidual map. Finally use the irreducibility of each chosen local model and the Borel Haar measure on its central quotient.

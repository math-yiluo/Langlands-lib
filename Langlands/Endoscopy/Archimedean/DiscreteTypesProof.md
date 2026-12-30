# From a compact matrix representation to highest weights

`discreteTypes` proves `DiscreteTypesStatement`. Write $K$ for the maximal compact subgroup of the connected slice $S$ and $\tau$ for its given matrix representation.

## Coefficients on the Cartan exponential

`DiscreteTypes.finite_exponential_coefficients` works for an arbitrary map $A$ from a real vector space $H$ into a finite-dimensional complex vector space $V$. There are only finitely many real-linear forms $\nu:H\to\mathbb C$ for which $e^{\nu(X)}=\ell(A(X))$ for some $\ell$ in the complex dual of $V$ and all $X$.

Indeed the left sides are multiplicative characters of the additive group of $H$. They distinguish the forms by differentiation along real lines at zero. By `linearIndependent_monoidHom` they are linearly independent. Choose one witnessing functional per form. The linear map given by composition with $A$ sends these functionals to the characters, so the functionals themselves are independent. The dual of $V$ is finite-dimensional.

## Finding a coefficient

Take $H=\mathfrak t$ and $A(X)=\tau(\exp X)$. For a detected parameter and representation $\pi$, `discreteSeriesParametrization` supplies a Harish-Chandra module realization. The split component of the slice is trivial, so the scalar-action hypothesis of `isAdmissibleLC_of_isUnitaryOnZeroGroup` holds with the trivial character. Admissibility identifies the Harish-Chandra space with the compact-finite vectors. A nonzero compact intertwiner $T$ from $\tau$ has finite-dimensional invariant image and therefore lifts to the Harish-Chandra space.

The positive system of the regular parameter has a defining element positive on every positive root in the imaginary-part convention. Apply `exists_compactHighest_in_subspace` to the nonzero image of the lift to obtain a compact highest vector $Tx$ of weight $\nu$. Choose a functional $b$ taking value one on $Tx$. The compact differential of the Harish-Chandra module satisfies `IsKTypeDifferential.exp_apply_of_mem_weight`. Thus

$$
b(T\tau(\exp X)x)=b(\pi(\exp X)Tx)=e^{\nu(X)}.
$$

The functional on the matrix space is $M\mapsto b(TMx)$. The coefficient bound now applies uniformly in the parameter and $\pi$. The differentiation above concerns the exponential characters alone, so the argument requires neither continuity nor irreducibility of $\tau$.

## Passing to discrete series

Apply `discreteCompact` to the finite set of forms just obtained. For each detected parameter, choose a detected representation having that parameter. `discreteSeriesParametrization` gives a parameter for every irreducible discrete series and gives equivalence of two representations with the same parameter, so the finite image of this choice meets all required equivalence classes.

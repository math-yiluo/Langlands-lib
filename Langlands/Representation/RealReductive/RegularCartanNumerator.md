# Local numerators on a translated regular Cartan slice

Write $S(x)$ for the exponential slice of a real Cartan and $a_i(g)$ for
the diagonal entries of the complex adjoint action in the chosen sorted
weight basis. `HasCartanSliceNumerator` expresses the germ identity

$$
e^{\rho(x)}\prod_{i<0}(1-a_i(gS(x)))\,\theta(gS(x))
  =\sum_j \kappa_j e^{\Lambda_j(x)}.
$$

Here the product runs over letters of negative real weight and all Cartan
forms are restricted to real slice directions. The definition allows any
finite family, so parameters can coincide. It comes from the denominator
normalization in `HasCartanSliceExpansion`.

For $g$ fixing the Cartan, `exists_cartanSliceTwist_of_regular` gives the
adjoint action along the whole slice. Comparing eigenvalues on each
nonzero basis vector identifies $a_i(gS(x))$ with the corresponding
`cartanSliceTwist`. Thus a chamber expansion on a neighborhood of zero
gives the germ identity, with exponents $w^{-1}\nu$ in the convention of
`cartanSliceWeylRate`.

Replacing $x$ by $x+y$ gives a germ at $gS(x)$ for every sufficiently small
$x$. Each coefficient acquires the factor $e^{\Lambda_j(x)}/e^{\rho(x)}$.
At a regular base point the slice stays regular near zero, so none of the
negative root factors vanishes by
`realWeight_zero_of_cartanSliceAdjointEigenvalue_eq_one`. Dividing the
identity term by term gives `geometricExpansion_of_cartanSliceNumerator`,
with exponents $\Lambda_j-\rho$ and the inverse root factors used in
regular Cartan radial differentiation.

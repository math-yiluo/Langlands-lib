# The undisplaced cone in a relative truncation integral

The split coordinates on \(\mathfrak a_J^K\) of
`AdelicRelativeTruncationGammaTermConeFit` use the projected simple
coroot vectors. The relative chamber has its simple-root coordinate
inequalities. `allRootCone_normalizedEdge` identifies its normalized edge
in a given root coordinate with the negative of the corresponding direction
of the root cone parametrization. The change of sign comes from parametrizing
the cone by the negative orthant.

`RelativeGammaAllRootTermStatement` separates the continued all-root cone
contribution from the \(\Gamma'\) integral in these coordinates. For the
input shift \(Z\), it produces the vector \(s\) with root coordinates of
\(\operatorname{pr}_J Z\) and a polynomial in the coordinates of the
all-root cone. The contribution uses that polynomial and the factor
\(e^{-\lambda(v(s))}\). It agrees with the usual integral of the
\(\tau_J^K\) term for every exponent in the half-spaces of convergence.

For an exponent nonzero on each all-root direction, subtracting this
contribution leaves a polynomial exponential in the displacement \(Y\)
with exponent maps
\(\lambda\circ\operatorname{pr}_{J\cup S}\circ(1-\operatorname{pr}_K)\)
for proper subsets \(S\) of the relative simple roots. The proof shifts
the split variable by \(s\), applies `coneIntegralAllRootTerm`, and pulls
the displacement back along the relative weight coordinate map.
Substituting in the all-root orthant gives the comparison at convergent
exponents.

`relativeGammaIntegral_sub_translate` applies the decomposition to the
difference of the integrals at displacements \(Y+Z'\) and \(Y\).
The all-root contribution cancels, leaving the same proper exponent set
and twice the degree-plus-multiplicity bound. This form is used before
integration over the remaining Iwasawa coordinates.

This is the relative coordinate form of the all-root contribution to
Zydor's constant-coefficient formula, with the deformation of the remaining
mixed cones as in `ConeIntegralAllRootTerm`.
[M. Zydor, *Periods of automorphic forms over reductive subgroups*, Theorem 4.1(2)–(4), p. 33](https://arxiv.org/pdf/1903.01697v2#page=33)

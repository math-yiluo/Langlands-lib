# From normalized orbital bounds to discriminant-weighted integrability

`generalLinearSchwartzDiscriminantIntegrability_of_orbitalBound` proves
`GeneralLinearSchwartzDiscriminantIntegrabilityReductionStatement`. It implements
the Weyl integration step from Corollary 2 to Corollary 3 to Theorem 2 of Laurent
Clozel, *Invariant harmonic analysis on the Schwartz space of a reductive p-adic
group* (1991), printed p. 106 (PDF p. 117), for the determinant window of `GL_n`
over a characteristic-zero nonarchimedean local field.

Write `σ` for the logarithmic matrix height. The comparison is `rationalHeight_id_eq_matrixHeight` in `GeneralLinearRationalMatrixHeight`. Evaluation of the identity matrix
representation on a rational point gives its matrix under the rational-point
equivalence. The two entry norms take the maximum of the same
residue-normalized absolute values, so `rationalHeight` for the identity
representation equals `matrixHeight` after transport. This also gives continuity
of the height in the matrix model. The standard integral compact is open, which
gives positivity and continuity of `rationalXi`.

Choose a finite set of torus representatives and compatible Haar and quotient
measures. For each torus `T`, the orbital bound supplies an exponent `r_T` and a
bound `C_T`. Torus Haar volume growth supplies a degree `d_T` such that
`(1 + σ(t))^(-s)` is integrable for `s > d_T`. Choose
`R = ∑_T (r_T + d_T + 1)`, so `s_T = R - r_T > d_T` for every `T`.

The torus height comparison supplies `B_T ≥ 0` such that
`σ(t) ≤ B_T + σ(g)` for `g` conjugate to `t`. Consequently
`1 + σ(t) ≤ (1 + B_T)(1 + σ(g))`. Splitting the power at exponent `R` into the
power at `r_T` and the extra power at `s_T` bounds the normalized orbital
integral at `R` by
`C_T (1 + B_T)^(s_T) (1 + σ(t))^(-s_T)`. The integral of this function over the
regular torus parameters in the window is bounded by its finite integral over
the full torus.

The nonnegative ordinary Weyl formula with square-root discriminants expresses
the weighted group integral as the finite sum of these torus integrals with
inverse Weyl group cardinalities. Measurability and nonnegativity of the group
weight turn finiteness of its Lebesgue integral into real integrability on the
window.

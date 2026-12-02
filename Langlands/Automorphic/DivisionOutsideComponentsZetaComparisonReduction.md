# Reduction of the comparison of local zeta quotients on `Ω`

`divisionOutsideComponentsZetaComparisonReduction` proves
`DivisionOutsideComponentsZetaComparisonReductionStatement`. It derives
`DivisionOutsideComponentsZetaComparisonStatement` from
`DivisionOutsideComponentsSemilocalZetaComparisonStatement`,
`DivisionMemberSphericalZetaQuotientStatement` and
`DivisionMemberZetaCharacterChangeStatement`. The three premises give
proportionality on an enlarged finite set of places for common local data,
equality and nonvanishing at the extra spherical places, and transport of
a local pair to a prescribed additive character.

## Lean proof

The proof uses the semilocal comparison to obtain a finite set `S ⊇ Ω`, common
characters `ψ₀`, common Haar measures `meas₀`, continuations for both summands,
and a nonzero constant `c`. At each place of `S \ Ω` the spherical comparison
identifies the quotients and gives a nonzero dual continuation. The numerator
and denominator polynomials of each nonzero continuation have only finitely
many zeros on the real spectral line. The proof uses
`finite_spectralPoint_roots` and `finite_reflected_spectralPoint_roots` to avoid
those zeros eventually. `Filter.eventually_all_finset` gives one eventual
condition for all of `S \ Ω`. The product there is nonzero and common to both
sides, so `Finset.prod_sdiff` and cancellation restrict the equality to `Ω`.

At `w ∈ Ω`, `divisionMemberZetaHaarChange` supplies a positive scalar `b_w`
for `T` and `b_{1,w}` for `T₁`. They scale the corresponding direct
continuations by `b_w` and `b_{1,w}` and the dual continuations by their
squares. The character-change premise then multiplies the dual
continuations by `C(d_w) * M_w` and `C(d_{1,w}) * M_w`, respectively, with
`d_w`, `d_{1,w}` nonzero and `M_w` common to both. The new direct
continuations are nonzero products in the rational function field.

Eventually the denominators at the direct and reflected spectral
points are nonzero. `RationalEvaluation.eval_mul` then shows that the
quotient for `T` acquires the factor
`b_w * d_w * M_w(q_w^(-(1 - t)))`, and that the quotient for `T₁` acquires
the factor with `b_{1,w} * d_{1,w}` and the same value of `M_w`. Taking products
over `Ω` uses the common product of the evaluations of `M_w` on both sides.
The new nonzero proportionality constant is

\[
c\,\frac{\prod_{w\in\Omega} b_w d_w}
        {\prod_{w\in\Omega} b_{1,w}d_{1,w}} .
\]

## Sources

The finite-product cancellation and character change follow the comparison
in P. Deligne, D. Kazhdan and M.-F. Vignéras, *Représentations des algèbres
centrales simples p-adiques*, 1984, B.1.e, printed pp. 80–81. The
semilocal premise uses the global functional equation and Euler
factorization of R. Godement and H. Jacquet, *Zeta Functions of Simple
Algebras*, 1972, Theorem and Corollary 13.8, printed pp. 179–182.

# Integrating the rectangle contour formula in additional parameters

Let `z` and `w` be opposite corners of a complex rectangle with
`z.re ≤ w.re` and `z.im ≤ w.im`. For an integrand depending on a
measure-space parameter, `HasIntegrableRectangleEdges` requires each of
the four edge functions to be jointly Bochner integrable against
restricted Lebesgue measure times the parameter measure `μ`. If `μ` is
s-finite, Fubini commutes each of the four interval integrals with the
parameter integral. Their signs and the factor `I` on the vertical edges
are those of `rectangleBoundaryIntegral`.

With the same corner ordering, s-finite measure and joint edge
integrability, consider an integrand `g x s / (s - p x)`. Suppose that for
`μ`-almost every parameter `x` the point `p x` is strictly inside the
rectangle and `g x` is complex differentiable on the closed rectangle.
The pointwise residue formula
converts the inner boundary integral to `2πi * g x (p x)`. Integrating this
identity gives `rectangleBoundaryIntegral_integral_div_sub`. This is the
single-pole calculation behind moving one centre parameter while retaining
the integration in the other centres.

C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci.
École Norm. Sup. 22 (1989), 605–674. `moeglin-waldspurger-1989-residual-spectrum`,
SHA-256 `a46e3549d05d2cd39f396ef326840f4484f3935ff3daa17e6339091962de9e94`.
Section III.6, p. 660 (PDF p. 57), formula (3).

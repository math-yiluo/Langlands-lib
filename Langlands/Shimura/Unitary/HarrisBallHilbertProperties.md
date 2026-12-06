# Hilbert-space properties of the weighted polynomial closure

Let \(W\) be a `BallSectionWeight r F` on a complex inner-product space \(F\),
and let \(\tau\) be a regular Levi action with
`W.toFun z = τ.toFun (ballLeviTrivialization z)` for every affine coordinate
\(z\). The representation \(\pi\) of `HarrisUnitaryGroup (r + 1) I d` acts on
the weighted closure `ballPolynomialSpace W`. Each \(\pi(g)\) preserves the
norm, hence the inner product. The inverse operator is \(\pi(g^{-1})\).

Suppose \(F\) is nonzero and finite dimensional and \(\tau\) is irreducible
on the compact origin stabilizer. For admissibility, choose one element of
this stabilizer acting on the degree-\(n\) polynomials by \(\eta u^n\), with
the powers of \(u\) pairwise distinct and \(\eta\ne 0\). Let \(V\) be the
action of this element on a finite-dimensional source representation. The
orthogonal projection onto degree \(n\) commutes with the element's action on
the closure. When \(\eta u^n\) is outside the spectrum of \(V\), the map
\(V-\eta u^n\,\mathrm{id}\) is surjective, so the degree-\(n\) projection of
every intertwiner is zero. Only finitely many degrees remain. The projections
in those degrees of the images of a source basis determine the intertwiner
because the homogeneous degrees have dense span. This embeds the intertwiner
space in a finite product of finite-dimensional spaces.

For square-integrability, assume the place index type \(I\) is finite. Give
the group its Borel measurable structure with measurable multiplication and
inversion, and take a left and right invariant s-finite measure \(\mu\)
finite on compact sets. A nonzero weighted constant
vector has a uniform \(L^2\) coefficient bound against all second vectors by
`eLpNorm_ballPolynomialConstant_coeff`. The same estimate applies to the
inverse measure. Joint continuity, unitarity, and topological irreducibility
allow `memLp_coefficient_of_bounded` to extend the estimate's
square-integrability conclusion to every pair of vectors in the closure.

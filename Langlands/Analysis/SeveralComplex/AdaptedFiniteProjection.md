# Finite projections adapted to a complex tangent space

The theorem `exists_integral_projection_with_bijective_fderiv` starts with a
finitely generated complex domain presented by `m` generators. It assumes
algebraic dependence for each family of `d + 1` elements and an analytic
parametrization in `ℂ^m` with injective derivative from `ℂ^d`. It gives `d`
polynomial coordinates over which the domain is integral. Their composition
with the parametrization has a bijective derivative at the designated point.

The dependence bounds the number of coordinates in Noether normalization
by `d`, so the normalizing family can be padded with zeros. A left inverse of
the parameter derivative gives `d` linear forms on the ambient space. The
adapted normalization lemma adds a sufficiently high power of a centered
normalizing coordinate to each linear form. The added powers have zero
derivative at the specified parameter and yield integral dependence.

The theorem `exists_finiteProjectionData_of_tangent` applies this construction
to a closed subset of `ℂ^m` on which the equations of the domain vanish. It
specializes separable integral equations to give a `FiniteProjectionData` on
the subset. When the parametrization lies in the subset near the designated
point, the inverse function theorem gives a neighborhood in the image of the
projection. A nonzero discriminant polynomial cannot vanish on that
neighborhood, so its pullback is nonzero in the domain.

This construction supplies the finite projection for the tangent-space comparison
in the proof of `reducedSubmanifoldSmooth`.

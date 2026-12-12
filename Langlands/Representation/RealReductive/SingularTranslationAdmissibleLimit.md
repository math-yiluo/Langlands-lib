# Admissible Hilbert limits from singular translation

`IsAdmissibleHilbertTensoringImage` means that a Hilbert representation is admissible and its canonical Harish-Chandra module maps equivariantly and injectively into the algebraic tensor product with range equal to the full joint generalized central eigenspace. This is the tensoring image used in Knapp, *Representation Theory of Semisimple Groups* (1986), p. 378.

`exists_admissibleHilbertTensoringImage` applies the Hilbert translation model to an admissible seed and a finite-dimensional factor. It composes the inverse of the Harish-Chandra equivalence with the inclusion of the generalized eigenspace. The inverse is surjective, so the resulting map has the required full range.

`exists_admissibleLimitOfDiscreteSeries_of_two_rho` takes a discrete-series seed of parameter `lam + 2 • rho Δ` and an irreducible finite-dimensional factor of lowest weight `-(2 • rho Δ)`. On a connected group with a compact Cartan, the full-slice seed is unitary and its irreducibility implies admissibility. The canonical Lie action preserves the lowest-weight vector conditions by uniqueness of the Harish-Chandra derivative. With the given singular infinitesimal character and the dominant integral shift, the Hilbert tensoring image satisfies `IsLimitOfDiscreteSeries`.

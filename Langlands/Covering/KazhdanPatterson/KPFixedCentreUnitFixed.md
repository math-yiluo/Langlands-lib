# Spherical image from the full unit factors

For a finite set $V$ of finite places, `KPTraceCoverData.HasOutsideUnits`
requires that the linear and covered local factors form an `IsTameUnitPair`
at each finite place outside $V$. The goal is to use the symmetry of the
full factorizable test even when the chosen compact cut lacks that symmetry.
These are consequences of the translation and periodicity identities for
central tests.

## A single local symmetry

`HasKPTestProduct.fixed` concerns a full product on a group $H$ presented
as a quotient of a restricted product. Suppose the action $R$ on a complex
Hilbert space has continuous orbits, is given by bounded linear operators
and is trivial on the central part of the discrete subgroup. For a two-sided
Haar measure, form the integral operator $T$ of a cut. If the factor at $i$
is invariant on the left by $k$, then the image of $T$ is fixed by the image
in $H$ of the element with entry $k$ at $i$ and identity elsewhere.

Indeed, translate the test using a Dirac measure on a one-point space.
`HasKPTestProduct.translateAt` changes just the one factor by translation
by the inverse, hence leaves the product unchanged. Surjectivity identifies
the full tests. `integral_cut_eq_of_full_eq` then equates the operators,
and `translate_action` computes the translated operator as the action of
the indicated element after $T$.

## Application to the two adelic groups

`HasOutsideUnits.cover` transports left invariance by the split integral
subgroup through `traceLocalEquiv_level`. `HasOutsideUnits.linear` uses
integrality of `kpTraceLinearCoordinate` and the description of the finite
integral ring. Both follow from bi-invariance of spherical coset functions.

For a restricted linear product realizing the full test,
`HasOutsideUnits.linearFixed` deduces `kpTraceLinearFixed V T` for its linear
cut operator. The unitary identification with functions on the rational
quotient and central periodicity give the triviality required above. Applying
the single-factor result on the determinant norm-one quotient, identifying
the single entry with the adelic place map and undoing the norm splitting
gives the asserted spherical vectors.

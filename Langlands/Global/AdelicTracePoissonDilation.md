# Poisson summation for translates by two adelic algebra units

`adelicTracePoissonDilation` proves `AdelicTracePoissonDilationStatement`. The algebra,
standard additive character, test function, and trace Fourier transform have the same
meaning as in `AdelicTracePoisson`. Given units `u, v` of the adelic algebra, the sum of
`Φ(u x v)` over rational `x` equals the sum of `Φ̂(v⁻¹ y u⁻¹)` over rational `y`, multiplied
by the inverse modulus of the additive automorphism `x ↦ u x v`.

The proof represents the automorphism by the transpose of its basis matrix so that it
acts on coordinate rows from the right. The inverse transpose in the adelic row Poisson
formula acts on the row with entries `c · Tr(L_(y b_j))`. By associativity and cyclicity
of regular trace this gives the frequency row of `v⁻¹ y u⁻¹`. The scalar-extension trace
formula identifies rational frequencies with a bijective reindexing of the rational
rows, and the basis coordinates likewise reindex the original sum. Applying
`EqualAnalytic.hasSum_poisson_mul` proves the summation identity with the inverse
absolute determinant.

`multiplicationMatrix` gives this coordinate matrix as an adelic general linear
group element. It varies continuously with the two units. In the module topology,
each entry of the matrix and its inverse is a continuous basis coordinate of the
product of two units with a fixed basis vector. Appending a scalar to the right
unit multiplies the matrix by the scalar matrix.

For a central simple algebra of reduced degree `n`, `multiplicationModulus_eq_reducedNorm`
computes the modulus as `|Nrd(u)|^n |Nrd(v)|^n` with idelic absolute values. Left and right
regular multiplication on the scalar extension have equal determinants. Indeed,
associativity makes their matrices adjoint for the regular trace form. Its Gram matrix
has unit determinant because it is the image of the nondegenerate rational trace form.
Taking determinants and cancelling gives the equality. The regular norm power formula
then converts both determinants in the two-sided map to reduced norms.

For an adelic group point `g`, `DivisionZeta.reducedNormAbs F A g` evaluates `adelicReducedNormAbs` on the corresponding algebra unit `DivisionZeta.adelicUnitEquiv F A g`.

For an adelic point in the canonical norm-one group, applying the inverse-right-regular
representation gives an adelic matrix of determinant absolute value one. Its determinant
is the reduced norm of the inverse point raised to the reduced degree, so the point has
reduced norm absolute value one. For a positive scalar, the scalar reduced norm formula
and the idelic absolute value give the scalar raised to the product of the reduced degree
and the field degree. These identities compute the modulus along the positive centre.

The translated rational series and its reflected series both converge absolutely.
For a division algebra, its rational units are in bijection with the nonzero rational
algebra elements. Reindexing by this bijection and separating the zero term in each
series gives `unitTheta_reflection`. The two separated terms are `Φ 0` and `Φ̂ 0`,
with the latter multiplied by the inverse modulus. The same reindexing shows that
`unitThetaNorm` is the absolute theta series `EqualAnalytic.thetaNorm` of the
test function in basis coordinates, evaluated at `multiplicationMatrix`.

Weil, *Basic Number Theory*, 2nd ed. (1973), Chapter XI, §2, printed p. 205, applies
Poisson summation after multiplying the variable by a unit and uses the reduced norm
to compute its additive modulus. The two-sided formula uses the same trace pairing and
the determinant of the composite of the two multiplication maps.

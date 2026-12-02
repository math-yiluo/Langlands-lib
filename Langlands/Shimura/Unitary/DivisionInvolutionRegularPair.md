# Regular pairs under an anti-isomorphism and inverse transpose

Let `D` and `D'` be central division algebras of the same reduced degree,
and let `a : D ≃+* D'ᵐᵒᵖ` induce a field equivalence `e` of their centres.
`inverseAntiUnits a` carries a unit `x` of `D` to `a(x⁻¹)` viewed as a
unit of `D'`.

`Corresponds.inverseTranspose_inverseAntiUnits` sends a matching regular
pair `(g, x)` in characteristic zero to the matching regular pair
`(e(ᵗg⁻¹), inverseAntiUnits a x)`. Here `e` on a matrix acts entrywise.

The proof applies `Corresponds.inv` and uses that transposition preserves
the matrix characteristic polynomial. The reduced characteristic polynomial
of a regular element is its minimal polynomial. Polynomial evaluation
commutes with coefficient transport by `e` and the ring map `a`.
Taking the opposite algebra also preserves the minimal polynomial, since
evaluation of a polynomial in a single element commutes with the opposite
map. The transported minimal polynomial divides the new reduced
characteristic polynomial. It has the same degree, since the two division
algebras have the same reduced degree. The monic polynomials therefore
agree. Irreducibility and separability pass along the field equivalence.

This is a calculation with the matching relation `Corresponds`. Badulescu
(2008), §2.3, uses equality of the characteristic polynomials on regular
semisimple elements in the local Jacquet–Langlands identity. Source
`badulescu-2008-global-jl`,
SHA-256 `bbfe20d3ae2c8f119898236a90bb6c9563b1662965844b153e2a71e72bb52b9d`,
file `0704.2920.tex`, lines 485–503. [Badulescu (2008)](https://arxiv.org/abs/0704.2920)

# Compactness of conjugators modulo scalars on the regular elliptic locus

`Langlands.JacquetLanglands.exists_isCompact_ellipticConjugators` concerns
`GL_n(F)` over a nonarchimedean local field `F`, with `n > 0`. Let `U` be a
compact set of regular elliptic elements and `K` any compact set. It gives a
compact `C ⊆ GL_n(F)` with the following property. Whenever `g ∈ U` and
`x⁻¹gx ∈ K`, some scalar multiple `z x` with `z ∈ Fˣ`, written
`GeneralLinear.scalar z * x`, lies in `C`. The proof uses only the
irreducibility of the characteristic polynomials of the elements of `U`,
which is the second half of `IsRegularElliptic`.

## Invertible intertwiners

The private lemma `isUnit_of_elliptic_intertwiner` works over an arbitrary
field. Let `a`, `b` and `m` be `n × n` matrices with `a m = m b`, where `m` is
nonzero and the characteristic polynomial of `a` is irreducible. Then `m` is
invertible.

The range `L` of `m` is invariant under `a`, since `a(m w) = m(b w)`. By
`Langlands.LinearAlgebra.aeval_intertwines` and the Cayley–Hamilton theorem,
the characteristic polynomial of `a` annihilates the restriction `r` of `a`
to `L`. The minimal polynomial of `r` divides this irreducible polynomial and
is not a unit, so the two are associated and the minimal polynomial has
degree `n`. The minimal polynomial also divides the characteristic polynomial
of `r`, whose degree is `dim L`. Hence `dim L = n`, so `m` is surjective and
therefore invertible.

## The compact set of normalized conjugators

Let `T` be the set of matrices whose entries all have valuation at most `1`,
with at least one entry of valuation exactly `1`. It is a closed subset of a
product of closed unit balls, which are compact by
`IsNonarchimedeanLocalField.isCompact_closedBall`. The closed intertwining
condition `g m = m h` cuts out a compact set `S` of triples `(g, h, m)` in
`U × K × T`. Let `D` be the image of `S` under the projection to `m`; it is
compact. A matrix `m ∈ D` is nonzero, since it has an entry of valuation
`1`, and it intertwines some `g ∈ U` with some `h`. By the intertwiner lemma
it is invertible. Let `C` be the inverse image of `D` in `GL_n(F)`. It is
compact because the inclusion of the invertible matrices is an embedding,
`BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal`
(`Langlands.BaseChange.FiniteAlgebraUnits`), and its range contains `D`.

Given `g ∈ U` and `x` with `x⁻¹gx ∈ K`, choose an entry of `x` of maximal
valuation and let `z` be its inverse. Then `y = z x` lies in `T` and
`g y = y (x⁻¹gx)`. Therefore `(g, x⁻¹gx, y) ∈ S`, so `y ∈ D` and `z x ∈ C`.

# Geometric scalar eigenvalues of the members of a segment

Let `Δ` be a segment (`KPSegment`) for a family of central covers `G r` of
`GL_r(F)`, over a nonarchimedean local field `F`, with a countable coefficient
group `A`. Assume the step `Δ.exponent` is positive and the base
representation is irreducible. Let `e ≠ 0` annihilate `A`, and let `a ∈ Fˣ`
have normalized absolute value below one.

`KPSegment.exists_geometric_scalarPower_eigenvalues` gives a nonzero complex
number `α` and a real number `0 < β < 1` such that the `e`th power of the unit
lift of the scalar matrix `a` (`coverScalarPower`) acts on the member `j` of
the segment by `α * β ^ j`, for every natural number `j`. The proof uses the
same data as `KPSegment.exists_injective_scalarPower_eigenvalues`. The base
has a central character `χ` (`exists_centralCharacter_of_irreducible_localCover`),
and the member `j` is the twist by the real power `Δ.exponent * (start + j)` of
the normalized absolute value `x` of the determinant of that central element.
Here `0 < x < 1`, so `α = χ(s) x ^ (exponent · start)` and `β = x ^ exponent`.

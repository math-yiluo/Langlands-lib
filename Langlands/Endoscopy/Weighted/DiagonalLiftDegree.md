# Degree of a finite diagonal lift

Let $T/F$ be the finite Galois extension of a `FiniteLift`, with cover
function field $E$ and deck degree $n$. The extension $T/E$ is also
finite Galois. `coverWeyl` maps its Galois group to the Weyl group of
the endoscopic Levi on the common character lattice. Indeed an
automorphism over $E$ has trivial projection by `projection_cover` in
`DiagonalToralLift`, so the coset formula for the lift puts its action in
this subgroup. The map is injective since `FiniteLift.faithful` detects
triviality on automorphisms fixing $E$.

By Lagrange's theorem and the Galois order formula, $[T:E]$ divides the
order of `leviWeyl D S`. The divisibility `leviWeyl_card_dvd` from
`ToralAlgorithm` bounds this order by divisibility into the ambient Weyl
order. The tower formula and `deck_finrank` from `DiagonalFunctionField`
therefore give

$$[T:F]\mid n\,|W|.$$

The primitive root in the pencil gives invertibility of $n$ in the
constant field by `deck_card_unit` from `DiagonalJetSections`. If the
ambient Weyl order is also invertible there, the divisibility makes
$[T:F]$ invertible, hence so is the order of $\operatorname{Gal}(T/F)$.

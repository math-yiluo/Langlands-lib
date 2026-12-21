# Computing the local Lie weight in the real fixed space

Halleck-Dubé, *The weighted fundamental lemma for non-split groups*,
arXiv:2611.26750v1, §16.1, p. 150, takes the hull over rational
parabolics with a fixed Levi. The local data in `LocalLieFamily` use
real cocharacter coordinates in the full space. The root arrangement
in `FixedLeviRow` lives in its fixed subspace. This module derives the
comparison needed to use the local integrals in `HeightBlock`.

For any two root subsets $M,S$, the isometric inclusion of the fixed
space carries the relative space for `inside e σ M` and
`relativeRoots e σ S` onto `relativeFlat e σ M S`. Indeed, its two
central subspaces have images `fixedFlat e σ M` and `fixedFlat e σ S`
by `map_inside` and `centralSpace_relativeRoots`. Intersection with the
orthogonal complement of the second commutes with this inclusion by
`mapSub_inf_orthogonal`. Orthogonal projection of each point commutes
with the inclusion by `restrictedRoot_mapSub` and `res_apply_self`.
The resulting isometry carries the projected ranges onto each other.
`projectedWeight_eq_of_linearIsometryEquiv` then gives equal volumes.
`projectedWeight_eq_paired` also checks that the subspace Borel structure
used by `projectedWeight` agrees with the intrinsic one.

Given a bijection from relative chambers to the indices of the rational
parabolic charts, `LocalLieFamily.chamberHeight` lifts each chart height
by `LeviHeight.lift`, regards it in the fixed space, and assigns zero
off the chambers. `InvariantCut.hull_eq` compares the two ranges after
negating the heights. Hence `LocalLieFamily.hull_eq_weight` recovers the
Arthur weight at any representative by `LocalLieFamily.weight`.

`LocalLieFamily.block` uses a chosen representative for each stabilizer
coset. By the preceding equality the hull volume is independent of this
choice. `HeightBlock.ofLie_value` now gives `LocalLieFamily.block_value`
with the original class coefficients and quotient measures. This
argument only needs a bijection of index sets. It does not construct
one preserving incidence, establish positivity of the orthogonal set,
or identify integrals over faces.

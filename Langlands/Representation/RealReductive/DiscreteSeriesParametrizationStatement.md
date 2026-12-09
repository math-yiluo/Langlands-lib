# Parametrization of discrete series

`Langlands.RealReductive.DiscreteSeriesParametrizationStatement` concerns an
inner-type linear real reductive group with connected `⁰G`. It uses
`S = R.zeroReductive hR`, a compact Cartan subalgebra `𝔱` of the slice, and a
Haar measure for the discrete-series and character predicates on `S`.
The torus `T` is `S.compactCartanSubgroup 𝔱`. The parameter predicate
`IsHarishChandraParameter` uses the shifted lattice `ρ + dX⁎(T)` and
`IsRegularParameter` removes the root hyperplanes. At a regular parameter `λ`,
the positive roots are those with positive pairing against `λ`.

Every irreducible discrete series of the slice has a regular parameter, and
every regular parameter is realized. Two representations with regular
parameters are equivalent by a bounded complex-linear isomorphism
intertwining the group actions if and only if their parameters are compact
Weyl conjugate. The predicate `IsWeylConjugate` uses the adjoint action of
the normalizer of `T` in the identity component.

On the smooth `K`-finite space of a discrete series of parameter `λ`,
`IsHarishChandraModuleOf` fixes the action of the group `K` and the complex
Lie algebra. The action of the centre of the universal enveloping algebra
is by the algebra character attached to `λ` for its positive roots and
zero split form. `IsInfinitesimalCharacterOfParameter` uses `λ` and its
positive system restricted along `S.compactPartInclusion 𝔱`. The centre of the
slice is contained in `T`, and its
operators on the Hilbert space are the scalars given by the continuous
torus character with differential `λ − ρ` for that same positive system.

Harish-Chandra, *Discrete Series for Semisimple Lie Groups II. Explicit
Determination of the Characters* (1966), §1, printed pp. 3–4, and Theorem
16, printed p. 96, gives the parametrization and character formula for
connected semisimple groups with analytically integral `ρ`, as assumed
in §39, printed p. 90. Borel and Wallach, *Continuous Cohomology,
Discrete Subgroups, and Representations of Reductive Groups*, second
edition (2000), II.5.1, printed p. 40, give the infinitesimal-character
normalization by highest weight `λ − ρ` and use the real form of the simply
connected complex group. Their proof of II.5.4, printed p. 41, uses the
product of a semisimple factor and a central torus for a connected reductive
group with compact centre.

The connected real form of the simply connected complex group gives a
finite central cover of the linear semisimple factor. On its compact torus,
`ρ` is integral because it is a sum of fundamental weights. Multiplying
the cover by the central torus gives a finite central cover of `⁰G`. The
compact Weyl group is unchanged under this cover. The character formula
shows that the centre acts by the shifted torus character `ξ_{λ−ρ}`. In
fact, roots are trivial on the centre, the Weyl group fixes the centre, and
the Weyl numerator is nonzero as a function because its characters are
distinct for regular `λ`. The representations of the cover that descend to
`⁰G` are precisely those for which `ξ_{λ−ρ}` is trivial on the kernel. This
is the shifted lattice on the original torus `T` used in the statement.

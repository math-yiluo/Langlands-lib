# Local terms of coincidence sections

`sectionCoincidenceLocalTermProportional` proves
`SectionCoincidenceLocalTermProportionalStatement` in universe `u`.

Let `ℓ` be a prime and `k` an algebraically closed field of prime
characteristic different from `ℓ`. Let `S` be a separated `k`-scheme of
finite type that is smooth of relative dimension one over `k`, so a smooth
curve over `k`. Let `X` be a separated `k`-scheme of finite type and
`p : X ⟶ S` a morphism over `k` that is smooth of relative dimension one.
Fix a section `τ` of `p`, an isomorphism `θ : Lτ^* Rp^! ℚ̄_ℓ,S ≅ ω_S` in
the bounded constructible category of `S` with
\(\overline{\mathbf Q}_\ell\) coefficients, and a point `x` of `S`. Then
there is an endomorphism `c` of the coefficient unit over `Spec k`. It is
chosen before the moving section and has the following property. Let `σ`
be a section of `p` and `D` the coincidence scheme of `σ` and `τ`, given
by a cartesian square. Let `B` be a one-point scheme, proper over `k`, that
is an open and closed subscheme of `D` lying over `x`. Then the local term
on `B` of the coincidence section of `σ` and `τ`, read through `θ`, is `c`
times the length of the local ring of `B` at its point. The length is
read in `ℕ`.

The statement is the relative coincidence form of SGA 5, Exposé III,
(4.12.1), pp. 111–112. The classical argument uses the supported divisor
classes of SGA 4½, Cycle, §§2.1 and 2.3. The Lean proof uses the exceptional
adjunction for supported classes with bounded constructible
\(\overline{\mathbf Q}_\ell\) coefficients and specializes a monic polynomial
family for the multiplicity calculation.

The relative diagonal gives a fixed section whose pullbacks are the moving
sections. Choose a smooth affine-line function cutting out the diagonal
near the point above the fixed section. On the chart, the two supported
classes from the diagonal and the origin are related through their
exceptional adjoints by an endomorphism of the unit on the support. Its
pullback to the reduced point is independent of the moving section.

A closed point `x` of `S` is a rational point, because `k` is
algebraically closed. Near `x`, an étale affine-line coordinate on `S` has
the reduced point `x` as its zero fibre. Because `S` is a smooth curve over
`k`, its stalk at `x` is a discrete valuation ring, and the germ of this
coordinate is a uniformizer. Pull the function of the diagonal chart back
along the moving section. On an affine neighbourhood in `S` of the image of
the component, it becomes a unit times a power of the coordinate. The
stalk of the one-point component `B` at its point is the quotient of the
stalk of `S` at `x` by that power, so the exponent is the length of the
stalk of `B`. Unit scaling preserves the affine-line class. The polynomial
power calculation writes it as the same multiple of the class pushed from
the reduced point.

Supported pullback along an open immersion with unchanged support is
bijective. It allows the reduced class to be fixed over the base before
restricting to a moving section's neighbourhood. The exceptional
coefficient exchanges for the moving and fixed sections agree upon
restriction to the reduced point. After composing with the given
coefficient identification, compatibility of the supported transpose
with open restriction and proper pushforward gives the local-term formula.
The nonclosed case is vacuous because a one-point closed component has
closed image.

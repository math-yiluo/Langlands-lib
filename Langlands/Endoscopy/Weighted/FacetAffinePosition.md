# Rational solutions to the affine transport equations

`Chart.Realizes.exists_position` gives a point of `Transport.Position` from a
normalized chart realizing the transport, under the prime and rank bounds of
`FacetSpecial`. The construction is internal to the chart formalism of
`FacetChart`. In particular, the proof does not require a special point,
a maximal split subtorus, or a building comparison.

## The finite set of displacements

Write $s_\tau(a)$ for `t.shift τ a` and $\tau a$ for `t.index τ a`.
`Chart.Realizes.root_multiplier` in `FacetGaloisBound` gives, for an absolute
Galois lift $g$ of $\tau$, the identity

$$gX_a=c_a X_{\tau a},\qquad \operatorname{ord}(c_a)=s_\tau(a).$$

Each root vector has open stabilizer by `isOpen_stabilizer` in
`FacetLiftGradeProof`, so its orbit is finite. The image tuple of all root
vectors determines the displacement. Indeed, `TransportGeneration.root_smul_eq`
recovers both the output label and the coefficient of a nonzero multiple of a
root vector. Choosing one lift for each distinct displacement therefore gives
an injection into the finite product of these orbits. This proves
`AffinePosition.finite_shift`.

For each $\tau$ the operation

$$s\longmapsto \bigl(a\longmapsto s(\tau a)+s_\tau(a)\bigr)$$

preserves the set of displacements. `shift_mul` composes two Galois lifts,
uses semilinearity, and takes valuations, which are Galois invariant.
The operation is injective since the root labels are permuted. On the finite
set it gives the permutation `AffinePosition.shiftPerm`, with the displayed
formula proved by `shiftPerm_apply`. Once each displacement has a linear extension to the
character lattice, `exists_position_of_linear` averages one such extension
for each displacement. Permuting the summands on roots gives exactly
$v(\tau a)+s_\tau(a)=v(a)$, with roots denoted by their labels. Only root
values enter this equation, so the choices of extensions away from the root
span do not matter.

## Extension to the character lattice

`linear_shift` first obtains a split chart in the residue characteristic by
`splitModelGood_of_pieces` with `splitWordModel`, `splitSubsystem` and
`splitChartRank`. The common word normalization gives the same integer
bracket coefficients in the original and split charts by
`exists_bracket_normalized` and `exists_bracket_normalized_opposite` in
`FacetSplitChartRelations`. For opposite roots these coefficients already
have nonzero residue. For a sum of roots that is a root, `root_bracket`
uses `five_le_of_good` and `SplitChart.raw_lie_ne_zero`, supplying the
opposite brackets to the latter. Thus the coefficient again survives
reduction. `int_unit` reduces the integer multiple of one in degree zero and
uses `FixesRational.addValuation_eq_zero_of_reduce`.

Comparing the Galois image of a bracket with the bracket of the images now
shows that the output multiplier has valuation equal to the sum of the two
input valuations. Both integer coefficients have valuation zero, even when
they differ. For opposite inputs the output vector is the toral coroot,
which moves with coefficient one by the tangent and coroot identities.
Consequently $s_\tau(-a)=-s_\tau(a)$ and
$s_\tau(a+b)=s_\tau(a)+s_\tau(b)$ whenever the indicated sum is a root.
Finally `exists_addMonoidHom_root_eq` in `FacetSplitCharacter` extends the
values via the base of the chart pinning and divisibility of the rationals.
Composition with the weight equivalence of the Levi coordinates gives a
rational point on the original character lattice.

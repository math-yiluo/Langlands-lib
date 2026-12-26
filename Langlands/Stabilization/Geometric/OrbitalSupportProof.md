# Support by change of basis on induced distributions

`orbitalSupport` proves `OrbitalSupportStatement`. The argument is the
passage from elliptic to induced constituents in Arthur, *A stable trace
formula I*, §7, pp. 93–97, carried out on whole induced distributions in
each semisimple part. It uses `transferRows`, `coefficientRecursion` and
`geometricExpansion`.

## Inverse transfer for induction

Fix one Levi of the family. The inverse identity in `transferRows` says
that, on the ordinary basis of the Levi, the inverse rows followed by the
transfer rows give the identity matrix. Apply to this identity the linear
map that sends the basis vector of `μ` to the induced distribution
`indΓ μ p`. By definition `indΔ ν p` is the image of the transfer row of
`ν` under this map. The result writes `indΓ μ p` as the combination of the
`indΔ ν p` with the coefficients of the inverse row of `μ`.

## The domains

The inclusion `Γ ⊆ ΓE` holds term by term. It uses the inclusion of the
elliptic ordinary domain in the extended elliptic domain from
`coefficientRecursion`, for the group and for each Levi.

The stable elliptic domain is by definition the intersection of the
extended elliptic domain with the stable basis, for the group and for each
Levi. For an induced index `δ` with an inducing `ν` of nonzero restriction
coordinate, the last clause of `RestrictionLaws` makes `δ` stable exactly
when `ν` is. Hence `Δ` equals the intersection of `ΔE` with the stable
basis whenever every Levi satisfies the restriction laws.

## The two spans

It suffices to place each ordinary generator in the extended span.

- An elliptic ordinary basis vector of the group is the combination of the
  extended basis with the coefficients of its inverse row. Each extended
  index with a nonzero coefficient lies in the extended elliptic domain by
  the definition of that domain.
- For an induced generator `indΓ μ p` with `μ` elliptic, use the inverse
  transfer formula above. Each `ν` with a nonzero inverse coefficient lies
  in the extended elliptic domain of the Levi, again by definition.

This gives the inclusion of spans on every part. The residual is the
invariant block minus the proper sum. Under the two generation hypotheses
it therefore lies in the extended span.

## Support of the coefficients

Fix a basis of one part and one index. If the coordinate at that index is
nonzero on an element of a span, it is nonzero on some generator, because
its kernel is a submodule. A basis vector has a nonzero coordinate only at
its own index.

- The invariant block lies in the ordinary span. A nonzero ordinary
  coefficient at `γ` thus comes either from the basis vector of an
  elliptic `γ` or from an induced generator `indΓ μ p` whose
  `γ`-coordinate is nonzero. That coordinate is the restriction
  coordinate `resΓ γ μ`. So `γ ∈ Γ`, and hence `γ ∈ ΓE`.
- The residual lies in the extended span. The same argument in the
  extended basis places every index of a nonzero residual coordinate
  in `ΔE`.
- In the quasi-split case `coefficientRecursion` identifies the endoscopic
  coordinates with the invariant coordinates. Their support then lies in
  `Γ ⊆ ΓE`. Otherwise the endoscopic coordinates are the ordinary
  coordinates of the proper sum, which lies in the extended span. An
  extended elliptic basis vector of the group has a nonzero ordinary
  coordinate only at an entry of its transfer row. Such an index lies in
  the extended elliptic ordinary domain by definition. Expand an induced
  generator `indΔ ν p` by the transfer row of `ν`. A nonzero coordinate at
  `γ` then needs some `μ` with a nonzero transfer entry from `ν` and a
  nonzero `resΓ γ μ`. Such a `μ` lies in the extended elliptic ordinary
  domain of the Levi, so `γ ∈ ΓE`.

These three facts are `Covers` for the orbital range with the sets `ΓE`
and `ΔE`.

## Expansions and the two comparisons

Assume `FormSupport`. Applied with these covering sets, `geometricExpansion`
gives the three expansions over `ΓE` and `ΔE`.

For the forward comparison use its orbital case. The coefficient
condition on `ΓE` is the first half of `OrbitalComparison`. Let `δ ∈ ΔE`
lie outside the stable basis. Then `δ` lies outside `Δ`, by the
description of `Δ` as an intersection, and the second half of
`OrbitalComparison` makes its residual coefficient vanish. So
`geometricExpansion` gives `FormsAgree` and `ResidualStable`.

For the converse use the two equivalences in `geometricExpansion`. They
need constancy of the Weyl data, local variation and the stable span
condition. Agreement of the forms gives agreement of the coefficients on
`ΓE`. Stability gives vanishing of the residual coefficients on `ΔE` off
the stable basis. An index of `ΔE` outside `Δ` lies outside the stable
basis, by the description of `Δ` again. Every part is allowed in the
orbital range, so no admissibility condition remains.

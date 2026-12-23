# Weyl comparison for matched pinnings

`MatchedPinning.WeylReduction` combines the reduction of the relative
constant with the comparison of logarithmic cups. This is a sufficient
criterion for constancy across tori in the descent of the absolute factor
of Mœglin–Waldspurger I.6.3(13).

For a [matched pinning](MatchedPinning.md) $E$ and a
[common model](WeylSpecialization.md) $M$ over its Weil group, the data
include the following.

* The root and coroot coordinates, odd multiplicities on the support,
  signed denominators and Weil lift give the two reduced cochains.
* The three adjunctions of [diagram reduction](DiagramReduction.md) use
  the logarithmic pairing of a specialization of $M$ on the full complexes.
* Two boundary witnesses compare the resulting representatives with the
  restrictions of the cycles of $M$ along a Weyl twist.

`WeylReduction.relative` proves $E.\mathrm{relative}=M.\mathrm{reference}^{-1}$.
The geometric cycle is formed from the pinned cochain and the image of
the **inverse** Lie splitting cocycle. Its point coordinate is unchanged,
so the semisimple root values still apply. Local constancy gives geometric
regularity. The dual cycle uses continuity and the odd multiplicities.
Diagram reduction cancels the induced pairing against the leading root
product with its type 3 correction. The specialization theorem then
identifies the remaining pairing with the reference value.

`compare` applies this computation to two pinnings using the same model,
including the same base group, cycles and invariant map. `Model.bundle`
allows this identification even when the two Weil groups are written as
projections from different structures. The root charts and splitting
fields may differ. `normalized` needs [unramified data](UnramifiedPinning.md)
only at the second pinning, where the integral Frobenius test gives one.
These results concern the input pinnings. They do not construct the
specializations or select the splitting convention for them.

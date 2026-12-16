# Away matching and rational comparison on a regular fibre

`fixedPoint_intertwiner` proves `HarrisKottwitzFibreIntertwinerStatement`.
The fibre condition identifies the class of the CM triple of the fixed
point. Its away entry is the framed Frobenius of the fixed tuple.
The away part of equivalence of triples gives ordinary conjugacy with
the away entry of the chosen representative.

For `fixedPoint_matchesAway`, write $\delta$ for the framed Frobenius and
$\gamma$ for the chosen entry. Take a similitude $u$ with
$u\delta=\gamma u$. Precompose the original frame with right multiplication
by $u$, using `AwayFrame.precomp` so that a compatible trivialization
of the Tate twist comes with this new frame. Its tensor linearity gives
equivariance for the left action of $A$. The conjugacy equation and
`traitVirtualTwist_frobenius` identify Frobenius. The form change by $1$
leaves the polarization unchanged. Inverting the trivialization gives
the required equality of pairings after evaluation at every retained place.

For the multiplier, matching of the rational and away entries identifies
their multipliers after diagonal extension. Conjugacy preserves that
character. `traitFramedFrobenius_multiplier` and `virtualMultiplier_trait`
identify its value on the framed element with the image of the full
multiplier of the virtual datum. The diagonal map is injective since there
is a prime greater than $p$. The reference has the same rational multiplier
by definition.

Finally, forget the pairing in `fixedPoint_matchesAway` and apply
`VirtualReference.exists_intertwiner` at the chosen away entry itself.
The resulting isomorphism is in the rational category, from the reference
to the fixed point, with both virtual Frobenii taken at the original period.

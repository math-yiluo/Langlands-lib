# Chamber representatives for components

For a parabolic pair $B$ write $H=G^\circ$ and $C=B.\mathrm{zeroLeviSubgroup}$.
The auxiliary `ChamberComponent.flagSubgroup B` is $H\vee C$. Its left cosets
record the component of an argument up to the right translations by $C$
that occur in parabolic induction. No normality of $C$ is required.

Suppose $B$ is minimal. `ChamberComponent.exists_rep` finds a compact
representative of each component in the parabolic normalizer. First choose
a compact element $k$ of the component by `compactCartanIdentityComponent`.
The identity component has the same Lie algebra, so the restricted pair
is minimal with the same positive roots. Apply `minimalPositiveChamberConjugation`
there to the image under $k$ of the regular element. Multiplying $k$ on
the left by the resulting compact element gives a representative taking
the regular element into the closed chamber. The chamber criterion
`ad_mem_parabolic_of_chamber` puts it in the parabolic subgroup.

Conversely, a compact parabolic element in $H$ belongs to $C$.
Indeed the restricted parabolic has the same parabolic subalgebra, and
$H$ is of inner type by connectedness. Apply the compact parabolic Levi
criterion there and use the description of the minimal zero Levi as the
compact part of the Levi. `unique_mod_zeroLevi` extends this conclusion
to compact parabolic elements in $H\vee C$ by factoring off the element of $C$.

`GenericPosition.mul_chamber_stabilizer` proves that changing the representative $g$
to $gz$ for a compact parabolic element $z$ preserves generic position for
the same character. The inverse of $z$ preserves the split part and the
parabolic subgroup. Parabolic conjugation thus preserves the radical and
permutes the positive roots. The permutation respects sums and hence
simplicity. Transport the witnessing root vector by the adjoint action of
$z^{-1}$, so the witnessing element of the Whittaker subgroup stays fixed.

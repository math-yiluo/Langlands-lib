# Recovering the full auxiliary character from stable regular values

For the central data of Arthur, *A stable trace formula III. Proof of the
main theorems*, p. 8 and §3, pp. 28–30, the character on the auxiliary
kernel alone does not impose equivariance under the full inverse image of
$Z$. Here `FullCentre.mem_orbital_iff` gives a criterion on the stable
orbital image for the stronger requirement. The hypotheses are those of
`LocalAuxiliaryCentral` in characteristic zero, with a locally constant
character and a compact zero fibre of the linear part of the full height
on the inverse image of $Z$.

Let $u$ be in the orbital image for the projected height and kernel
character. Then $u$ has a test representative with the full inverse
character and compact support on the full height fibres if and only if
$$
  u(zp)=\widetilde\zeta'(z)^{-1}u(p)
$$
for all regular points $p$ and lifts $z$ of central elements. The values
are the stable sums of `StableSpace`. Given `TargetLevi`, it suffices to
check this identity for $p$ in the common regular locus. Indeed, on each
slice the equality becomes a comparison of compact orbital classes using
`CentralTranslation.stableMap` and the shift of height. Stable separation
proves equality of these classes (`equivariant_of_common`).

## Proof of sufficiency

`compact_translates` first translates the compact zero fibre of the
linear height on the lifted centre to obtain compactness of each
nonempty full height fibre there. At a given projected height every
multiplier can be moved by a kernel element into a fixed finite union
of these compact fibres.

Choose a representative $f$ with the kernel character. For a central lift
$z$ with zero shift of the projected height, apply this result at the
height of the identity. The normalized twist of $f$ by the resulting
$cz$ is identical to that by $z$ since the normalized kernel action
fixes $f$. The compact set of multipliers and uniform level of $f$
therefore give the finite orbit required by `centralTwist.exists_equivariant`.

The property `Represents` asks for every height cut to be a compact
auxiliary test with the prescribed orbital class there. It is preserved
by finite nonempty averages by linearity. For a normalized twist by $z$,
the cut at $b$ is the corresponding translation and rescaling of the cut
at $b+L(z)$, where $L$ is the linear part of the projected height chart.
By `CentralTranslation.stable_orbital`, separation on the orbital quotient,
and the assumed character law, this test has exactly the required class
(`represents_twist`). Finite averaging and extension along the central
height orbits now give a uniformly smooth equivariant function agreeing
on each fibre with a function satisfying `Represents`. Equality on that
fibre preserves the cut. `HeightComparison.mem_ac` gives compact support on the
full height fibres, so this single function realizes $u$. Necessity is
`FullCentre.equivariant`.

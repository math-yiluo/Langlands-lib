# Discrete realization by locally finite families

This module defines `PacketTable.Transfers.Fibre.LocallyDiscrete`, a locally
finite form of `Fibre.Discrete` (module
`Langlands.Endoscopy.Classification.LateComparison`). It also states
`LocallyDiscreteStatement`: when every point of the group at the key lies in
its identity subgroup, a fibre that is locally discrete and satisfies the late
identity `Fibre.Extracted` is discrete.

Sources:

- J. Arthur, *The Endoscopic Classification of Representations: Orthogonal
  and Symplectic Groups*, AMS Colloquium Publications 61, 2013, §7.4:
  identity (7.4.16) and Proposition 7.4.3, printed p. 424.
- C. P. Mok, *Endoscopic classification of representations of quasi-split
  unitary groups*, arXiv:1206.0882v5, §8.4, identity (8.4.10).

## The definition

Let `F : D.Fibre x` be a fibre. `F.LocallyDiscrete` says the following for
every character `ξ : F.dual`. There are an index type `ι` (in universe `n`),
discrete terms `π : ι → (B.group x).DiscreteTerm`, and weights
`w : ι → ℝ` with `0 ≤ w s` for all `s`. For each identity test `f`, only
finitely many `s` have `w s * θ_{(π s).label}(f) ≠ 0`. For every identity
test `f`,
$$F.R.main\,f\,(F.R.chosen\,\xi) = \sum_s w_s\,\theta_{(\pi s).\mathrm{label}}(f),$$
where for each `f` the sum runs over the finitely many nonzero terms. Here
`θ = LocalGroup.theta` is the distribution character.

`Fibre.Discrete` asks for the same expansion with a finite index `Fin n`, the
same for all tests. So `LocallyDiscrete` allows infinitely many terms
overall, provided each test sees only finitely many of them.

This is the form that the global argument provides directly. In Arthur
(7.4.16) and Mok (8.4.10), the left side is a sum over the irreducible
unitary representations `π` at the distinguished place. Each is weighted by
the nonnegative multiplicity of the discrete automorphic representations
with fixed components away from that place and component `π` at that place.
For a fixed test only finitely many `π` contribute. The finiteness of the
whole sum is a separate matter.

## The statement

`LocallyDiscreteStatement` takes a fibre `F` at a key `x` and assumes:

- every point of `(B.group x).X` lies in `(B.group x).identity`;
- `F.LocallyDiscrete`;
- `F.Extracted`, the late identity: the selected Fourier coefficients and the
  equality of `∑ ξ, F.R.main f (F.R.chosen ξ)` with
  `Late.orbitCount * B.arthurTrace x f`.

It concludes `F.Discrete`.

## Mathematical content

Combine the families over all `ξ ∈ F.dual` into one family indexed by pairs
`(ξ, s)`. It is still locally finite, because `F.dual` is finite. By
`Fibre.Extracted`, its character sum equals `Late.orbitCount` times the
normalized packet distribution `PacketTable.arthurTrace`. By the definition of
`ECR.Spectrum.distribution`, that distribution is a finite linear combination
of the characters of the packet's labels. A nonnegative, locally finite
character expansion that agrees with a finite combination of characters has
only finitely many terms of nonzero weight. This is
`SelectedFinitenessStatement` (module
`Langlands.Endoscopy.Classification.SelectedFiniteness`), which assumes that
every point lies in the identity subgroup. So for each `ξ` only finitely many
terms have nonzero weight. Enumerating them gives the finite expansion that
`Fibre.Discrete` requires.

Arthur draws the same conclusion in the other direction: from (7.4.16) he
deduces that the right side is a finite sum of characters (Proposition
7.4.3). Here the late identity supplies the finite right side, and the
finiteness of the left side follows.

## Scope

The hypothesis that every point lies in the identity subgroup excludes the
even orthogonal case. There, identity-component tests do not separate a
representation of the full orthogonal group from its twist by the sign
character, and this statement makes no claim. The statement uses
`Fibre.Extracted`, so it applies once the late identity for the fibre is
available. It does not apply at the stage of `Fibre.Earlier`.

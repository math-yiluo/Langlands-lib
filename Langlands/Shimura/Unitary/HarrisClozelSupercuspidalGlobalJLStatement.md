# Global Jacquet–Langlands for the Harris division algebra with supercuspidal source components

`Langlands.Shimura.HarrisClozel.HarrisClozelSupercuspidalGlobalJLStatement`
takes a central simple division algebra `A` of degree `r+1` with a second-kind
involution over the CM extension `E/E₀`. The additive adelic quotient of `E`
is compact. The completed algebra is division at the two distinct places
`v` and `w = conjPlace E v` and is split at all other finite places.

The source is a cuspidal realization `S` of `GL_(r+1)` over `E` with a
unitary central character and a unitary form that computes the
determinant-band inner product. The forms in `S` are invariant under scalar
ideles with finite component one and the same positive real value at every
infinite place. The spectral presentation `P` has irreducible admissible local
components at every finite place. Its components at `v` and `w` are
square-integrable and supercuspidal, with supercuspidality measured by
`LocalRealization.IsSupercuspidal`.

The statement produces a single closed irreducible invariant subspace `T`
of the canonical quotient `L²` for the unit group of `A`. The connected
reductive group and the split-torus-character input specify the canonical
right action. At every finite place, an irreducible admissible representation
embeds equivariantly into the restriction of `T` along the actual place
inclusion. At the two division places it satisfies
`completionJacquetLanglandsPair` in a chart of the completed algebra.
At each other finite place it agrees with the source local component in a
matrix-algebra chart. The chart over the infinite adele ring gives a common
closed irreducible constituent of the archimedean restrictions of `T` and
the source adelic Hilbert completion.

## Source and use

This is the two-place, supercuspidal case of the existence assertion in
Clozel, *Représentations galoisiennes associées aux représentations automorphes
autoduales de GL(n)* (1991), §3.1, Theorem 3.3(i), p. 108. The CM application
in §5.3, pp. 142–144, uses the transfer at a conjugate pair of places.
Triviality on the positive diagonal split center allows the source to be
compared on the canonical quotient. In the CM application, conjugate
self-duality makes the character on the positive diagonal equal to its
inverse. Connectedness of that diagonal and continuity of the character
then give triviality.

The Harris division-group transfer in the cohomological construction uses
this statement in place of `HarrisClozelGlobalJLStatement` when the source
has supercuspidal components at the two places. The same summand `T` supplies
the split-place matching hypothesis of `HarrisClozelInvolutionStabilityStatement`.

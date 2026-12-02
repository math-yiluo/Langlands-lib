# Involution stability for the Harris transfer with matching at every place

`Langlands.Shimura.HarrisClozel.HarrisClozelRestrictedInvolutionStabilityStatement`
uses the source and division datum of `HarrisClozelSupercuspidalGlobalJLStatement`.
The division algebra `A` over the CM field `E` is division at the two distinct
conjugate finite places `v` and `w` and splits at the other finite places.
The source is a cuspidal realization `S` of `GL_(r+1)` with conjugate self-dual
class, trivial action of the positive diagonal split centre, and a unitary
central character. Its spectral presentation has irreducible admissible
finite components, square-integrable and supercuspidal at `v` and `w`. The
unitary form computes the determinant-band inner product of the source.

The proposition applies to each closed irreducible summand `T` of the
canonical quotient `L²` of the adelic unit group of `A` that has the
matching constituents specified by the supercuspidal transfer. At each finite
place an irreducible admissible constituent embeds in the restriction of `T`
to the actual local group. That constituent is related to the source component
by `IsDivisionLocalTransfer` at `v` and `w` and by `IsSplitLocalTransfer` at
every other finite place. At infinity `IsInfiniteTransfer` supplies a common
closed irreducible Hilbert constituent of `T` and the adelic Hilbert completion
of `S`, using a chart over the infinite adele ring.

The scalar tower from `E₀` through `E` to the adeles of `E` is used in
`divisionAdelicInvolution D`. The conclusion `IsInvolutionStable D T.toRepresentation`
gives an isometric equivariant linear equivalence from the pullback of `T`
by this involution to `T`.

## Mathematical origin

The target is the stability of the transferred summand in Clozel (1991),
§3.1, Corollary 3.4, printed p. 108. Clozel takes the transfer with matching
at every place from Theorem 3.3(i) on the same page. This formulation keeps
that full constituent matching in the hypotheses and specializes the two
division-place source components to be supercuspidal, as in
`HarrisClozelSupercuspidalGlobalJLStatement`. Clozel uses the involution
stability of the transferred representation in the unitary descent in
§5.3, printed pp. 142–144.

Source `clozel-1991-selfdual-galois`,
SHA-256 `9de7c13c9ae108e481de170327a06e44845cf87a6aabc1d5600176ee695e91ac`.
[Clozel (1991), Theorem 3.3(i), Corollary 3.4 and §5.3](https://www.numdam.org/item/PMIHES_1991__73__97_0/).

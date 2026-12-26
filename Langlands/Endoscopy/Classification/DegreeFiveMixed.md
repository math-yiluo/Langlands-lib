# Mixed parameters through standard degree five

The block expansion of a local Arthur parameter and the two special linear
factors are those of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local
intertwining relations and co-tempered A-packets*, arXiv:2410.13504v3,
§§1.5–1.6. The degree bound here is a consequence of the expansion and the
commuting actions in `MixedDegree`.

`PacketTable.mixed_distinctGood` concerns a presented key for which neither
special linear factor acts trivially. Suppose the standard degree is at most
five and, for each entry in the chosen half of the paired remainder, the
catalogue model of its partner realizes the conjugate contragredient
(`DualModels`). Then the remainder is empty and the good family is injective.
This conclusion concerns the blocks in that presentation. It gives no
character relation on its own.

`PacketTable.PureSource` means that one common factor acts trivially on a
multiset of blocks. `Index.slInclusion` uses `true` for Arthur and `false`
for Deligne. In degree at most three at most one occurrence has dimension
above one. On that occurrence `CubicPair.dichotomy` gives a trivial factor,
since the two actions commute. Both actions are trivial on each line. This
proves `pureSource_of_le_three` for arbitrary submultisets.

Now consider two occurrences of equal dimension such that triviality on
the first implies triviality on the second for each factor. For two lines,
remove both and apply the preceding result in degree at most three. For
larger occurrences remove only the second, again leaving degree at most
three. Reinsert the omitted occurrences with the same trivial factor.

For repeated blocks this implication is immediate. For a conjugate-dual
pair the two source inclusions are pointwise fixed under conjugation, also
in the unitary case since the Weil coordinate is the identity. The
intertwining matrix in `DualModels` then cancels to give the implication.
In either case `DeligneDetection.trivial_iff` applied to the restricted
trace presentation gives triviality of the same factor on the full
parameter. This contradicts mixedness. The proof uses no realization of
the residual multiset as a parameter of a smaller group.

# Flat extension of a pullback of rings

Let $A \to B$ be flat. Suppose that $P=X\times_Z Y$ in commutative rings
with compatible structural maps from $A$, and similarly that
$P'=X'\times_{Z'}Y'$ with maps from $B$. A compatible map of these diagrams
is given. If the maps on $X,Y,Z$ exhibit $X',Y',Z'$ as extensions of
scalars from $A$ to $B$, `pushout_pullbacks` proves that $P'$ is the same
extension of $P$. All four extension properties are expressed as pushout
squares in `CommRingCat`. This internal result is useful for restrictions
of sections to smaller affine opens and for flat changes of base.

The definition `linear` converts a ring map between rings with given
structural maps into a linear map using the compatibility equation.
`pushout_iff_baseChange` applies the equivalence between ring pushouts
and algebra pushouts to characterize them by module base change for this
linear map.

Each ring pullback gives a left exact sequence of modules
$$0\longrightarrow P\longrightarrow X\times Y\longrightarrow Z,$$
where the final arrow takes the difference of the images. The proof of
exactness uses the elementwise universal property of the pullback.
Base change commutes with the binary product by `IsBaseChange.prodMap`.
Flatness now allows the use of `IsBaseChange.of_left_exact` on the map
between the two sequences. This gives module base change for the first
term, which yields the required ring pushout.

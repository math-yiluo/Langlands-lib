# The distinguished finite rigid class

This combines the arithmetic inputs of Tate's diagram in Kaletha,
*Global rigid inner forms* (2018), §3.1, with the finite rigid cup
product of §§3.2–3.3. The diagram here uses full idèles. The
degree-zero component goes to geometric units through ratios of
principal idèles.

For the fixed embeddings and index $i$, `Index.tateLocal` selects the
fundamental idèle cocycle at every place, using the single-place sign
at infinity. A `TateCocycle` is `IsFundamental` if its global component
at every reference place has the arithmetic global class and each
local component at a chosen lift has the class of `tateLocal`.
For an admissible $i$, `LevelH2.IsDistinguished` means that the given
class is the finite rigid cup product of such a cocycle. This predicate
includes no choice of a particular simultaneous lift.

`LevelH2.IsDistinguished.unique` proves uniqueness. Admissibility gives
a reference place, the global and local classes determine the middle
class by `TateCocycle.class_eq_of_components`, and the finite cup product
depends only on this class.

For existence, `Index.InfiniteCompatibility` asks for equality of the
projected and restricted classes at the infinite places in the set.
`infiniteCompatibility_of_real` derives it from
`ClassFieldTheory.Global.RealFundamentalClassStatement`. If every
infinite place of $F$ is complex, `infiniteCompatibility_of_complex`
proves it directly since every local group at infinity is trivial.
Finite-place compatibility follows from `tateFinite_compatible`.

Given this archimedean comparison, `fundamentalComponents` collects the
compatible classes and `fundamentalComponents_spec` proves that the
simultaneous lift is fundamental. Applying the finite cup product to the
lift defines `Index.distinguishedClass`. This gives
`LevelH2.existsUnique_distinguished` at a single admissible index.

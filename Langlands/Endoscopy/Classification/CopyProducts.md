# Ordinary product data from connected tuples

`SimpleLifts.CopyProducts` gathers the input independent of the choice of
extensions. It includes the global pair factors and signs, multiplicity-free
supplementary packets with surjective pairing, an auxiliary family, and
weighted connected tuples. In the even orthogonal case with all blocks of
even degree it also requires a `CopyFamily.Flip` at a supplementary place
with `EvenFactors`, `EvenAction` and injective pairing.

`product` takes joint reflected places `R` and discrete samples `C`. It
builds `C.ProductData` on the dependent sum of the extension rows by lifting
the flip via `Flip.outerRows`. Surjectivity of the central quotient supplies
a section. For the unshifted component at the distinguished place, it takes
the trace of the presentation from `C.exists_sum` times the kind index, as
in `C.Evaluates`.

`extensions` uses the fibre relation fixing the copy and supplementary
labels. The weight and auxiliary label depend only on the copy. Uniqueness
and completeness follow from `CopyFamily.ext` and `CopyFamily.complete`.
For an even orthogonal group with only even-degree blocks, `projected`
therefore extends a connected comparison to the two components by
`ExtensionRows.projected`, using regularity at the distinguished place.

`Parts` assigns each connected tuple to a parent with the weight equal to
the parent multiplicity times a natural number of copies. `fibreRows` keeps
this assignment on all extensions. Write $d=2^{|\operatorname{Option}(T.V)|}$
and $V_j$ for `value`, the auxiliary trace times the connected character
product on the projected and averaged tensor. Provided each connected label
admits an extension, `sum` proves that summing the full trace term at a fixed
index $j$ gives $d V_j$ by `JointExtensions.sum`. Consequently if the
individual character at parent $i$ equals

$$
\mathrm{scale}\cdot\mathrm{componentFactor}\cdot d
\sum_{j\colon\mathrm{parent}(j)=i}\mathrm{copies}(j) V_j,
$$

`Parts.expands` gives `FibreRows.Expands` on the full rows. The proof
splits the dependent sum by the tuple index before testing the parent.
These identities leave the construction of the connected tuples and the
individual character formula as hypotheses.

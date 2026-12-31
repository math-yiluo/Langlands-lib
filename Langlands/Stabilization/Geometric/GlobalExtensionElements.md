# Semisimple cosets of global extensions

The recursion in the proof of Arthur, *A stable trace formula I*, §8,
Proposition 8.1, (8.2), pp. 105–106, removes the self term and sums over
the other extensions. This module derives a test for the extension list
in `GlobalExtensionOrbits` and proves that the correction sum has no
terms in the full group case under the hypotheses below.

Fix the inclusion of the Levi over its Weil group. If two extensions have
an element $x$ in common in their semisimple cosets, both cosets are
$x Z(\widehat G)$. Multiplying by a central element preserves the
centralizer in the dual group. The dual subgroup of each datum is therefore
the identity component of the centralizer of $x$. The product condition in
`IsExtension` recovers the full subgroup over the Weil group from this dual
subgroup and the same embedded Levi datum. This proves `eq_of_mem` and
`elements_injective` for the marks. In particular, `enumerate` constructs
an enumeration from a list of extensions whose cosets are pairwise disjoint
and meet the coset of every eligible extension.

`CentralImage` asks that the connected fixed centre used in the Levi mark
map into the centre of the ambient dual group. Under this condition, every
eligible coset contains the image of the Levi semisimple element. The
preceding argument gives `subsingleton_of_centralImage`, which allows the
extension set to be empty.

For `centralImage_of_onto`, assume that the inclusion is surjective on the
groups over the Weil group. Compatibility with projection makes it surjective
on dual groups. Ellipticity of the Levi datum puts its connected fixed centre
inside the Levi dual centre, whose image is then central in the ambient
dual group. In `PrincipalTest.atTop` the principal test and an enumeration
of the extensions with this surjectivity give `AtAdded` at the full group
for an active entry. Indeed, the self term exists, and injectivity of the
enumeration leaves no other term. The measured comparison and the ordinary
integral normalization are supplied by the principal test.

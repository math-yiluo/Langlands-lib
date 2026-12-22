# Root comparison on the inverse image of a Levi

The inverse image of a Levi in a simply connected cover has the same
maximal torus as the ambient cover, but it may have fewer roots.
`DiagramLeviRoots` records an injection of roots with the usual root and
coroot identities. It requires the image to contain the symmetric roots
for the chart and the covering Levi to receive the barred endoscopic
roots with their matching coroots under the folding hypothesis. The full
case `DiagramRootCover` gives this data by `toLevi`.

`DiagramRootChart.RootSymmetric.vanish` explains the symmetric root
condition. The sign-reversing automorphism fixes each rational
cocharacter, so its pairing with the root is its own negative. In a
Levi defined by vanishing on such cocharacters, every symmetric root
therefore occurs.

`root_ext` distinguishes ambient roots by their restrictions, since the
cover maps onto the coroot lattice. Testing two equal restrictions on
both coroots gives the two Cartan pairings equal to two. It follows that
the mates of the barred endoscopic roots have exactly the ambient
indices of the root table. Thus `neutral_iff` recovers the neutral dual
roots in the Levi from the ambient neutral root criterion using only
injectivity of the root map. `regular` restricts ambient regularity to the
cover, and `symmetric_value` lifts the evaluation of any symmetric root
to a root value on the covering Levi.

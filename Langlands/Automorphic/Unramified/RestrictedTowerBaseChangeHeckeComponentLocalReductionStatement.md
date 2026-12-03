# The tower comparison from the adjacent-step comparison

`RestrictedTowerBaseChangeHeckeComponentLocalReductionStatement`
reduces the restricted comparison of finite Hecke components to
`IsobaricWeakBaseChangeLocalConstituentsStatement`. The one-step comparison
propagates equality of multisets of local constituent classes under two
supplied isobaric weak base changes, with unitary supercuspidal constituents
at the places being compared.

The reduction applies the local comparison along the chain of weak base
changes. This specializes the local comparison in Arthur–Clozel,
Chapter III, Theorem 5.1, printed pp. 212–213, to the successive transfers
in the hypotheses. The tower argument and its endpoint identifications
are the following deduction from the one-step statement.

If the two components at the bottom are isomorphic, the corresponding
singleton multisets of local classes agree. Transport to the bottom
level of the tower preserves this equality. Restrict the unique top
place to each level. Each restriction is the unique place above the
restriction to the preceding level, since every finite place of an
intermediate field extends to the top. The one-step comparison therefore
preserves equality at every level, including the terminal level.

Transport from the terminal level to the top field gives equality of the
local class multisets of the two rank-one endpoint families. A local
class of a rank-one constituent determines its character on the
multiplicative group of the completion. For each such character, the two
sets of indices at which it occurs have the same finite cardinality.
Choosing a bijection on each of these fibers gives a reindexing matching
the two families at the top place. This contradicts the hypothesis.
For a tower of length zero the argument uses only the endpoint
identifications.

Source `arthur-clozel-1989-base-change`, SHA-256
`c2e47ee562810367ebcacd3f1c242eda40b9e78b271668e36d99ce31001f9a19`.

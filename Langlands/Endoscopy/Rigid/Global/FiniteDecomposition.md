# Finite decomposition groups and completed fields

`Index.finiteDecomposition` identifies two descriptions of the local
group for the finite-place component of Tate's diagram in Kaletha,
*Global rigid inner forms* (2018), §3.1. Write $E$ for the fixed field
at the index and $v$ for a finite place of $F$. The group on the
rigid side is the quotient of the absolute Galois group of $F_v$ by
the inverse image of the global level subgroup. The group on the class
field theory side is $\operatorname{Gal}(E_w/F_v)$.

The embedding $\overline F\to\overline{F_v}$ restricts to an embedding
of $E$. The construction `Galois.placeOfAlgHom` selects $w$ by the
corresponding factor in the product decomposition of $F_v\otimes_F E$.
`finiteEmbedding` extends this restriction to $E_w$. Restriction of
absolute local automorphisms to $E_w$ is surjective by extension of
embeddings to the algebraic closure.

Both groups embed into $\operatorname{Gal}(E/F)$. Checking on elements
of $E$ shows that the two maps from the absolute local group to this
global group coincide. The two surjections then give equality of the
images. Composing the isomorphisms with this common subgroup gives
`finiteDecomposition`. The lemma `finiteDecomposition_spec` gives
compatibility with the inclusions, and `finiteDecomposition_mk` gives
compatibility with restriction from the absolute local group.

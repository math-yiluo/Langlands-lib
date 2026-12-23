# Unframed Picard representability on a geometric curve

The comparison in Ngô, *Le lemme fondamental pour les algèbres de
Lie*, §§4.8–4.9 and 5.6, relates the full regular centralizer to a group
obtained from the normalized cameral curve. The passage from torsors
to an ordinary smooth group of classes involves a representability
question distinct from the computation of the affine rank.

`SectionsEmbedInFiniteEtale Y J` specifies an injection of functors of
groups from sections of \(J\) on \(Y_T\) to the points of some finite
étale commutative group \(F\) over the ground field. It includes
naturality and injectivity for every test \(T\), including nonreduced
schemes. It does not require every point of \(F\) to lift.

`UnframedPicardPremise` is a conditional input for a smooth proper
geometrically connected curve over an algebraically closed field and
a smooth affine commutative group \(J\) with this section bound. It
asks for a smooth commutative group representing the fppf sheaf of
classes of \(J\)-torsors, with the law induced by contracted products
as in `UnframedPicardRepresentation`. It makes no assertion about the
affine rank, the component group or properness of the neutral component.
This geometric premise isolates the additional representability input
needed by the comparison.

`UnframedPicardOfComparisonStatement` assumes a morphism \(J\to K\)
which is invertible on a nonempty open and `FiniteEtaleSections Y K`.
It concludes the section bound for \(J\) and, under the named premise,
existence of an unframed model. In the cameral application the open is
the regular semisimple locus and \(K\) is the normalized comparison group.

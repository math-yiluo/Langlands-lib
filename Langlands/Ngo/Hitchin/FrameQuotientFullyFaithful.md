# Recovering Picard arrows from the frame quotient

The quotient assertion in Ngô, *Le lemme fondamental pour les algèbres
de Lie*, §4.5.6 and Proposition 4.5.7 (pp. 62–63), entails full
faithfulness. `toFrameQuotientFullyFaithful` establishes this for the
functor from the Picard fibre to the quotient fibre over each test
scheme at a fixed field-valued parameter. The hypotheses are smooth
affine coefficients and a `RigidifiedRepresentation` of the framed
classes. In particular the argument allows a test on which the frame
torsor has no section.

## Descent of a Picard arrow

Suppose lifts of two Picard objects $Q,R$ over an fppf cover have the
same framed class. The identifying isomorphisms $c,d$ then have a common
source. Composing $c^{-1}$ with $d$ gives a local arrow from $Q$ to $R$.
For two maps into the cover with equal composite to the test, denote the
restrictions by subscripts 1 and 2. The two restrictions of the arrow
agree if

$$c_2^{-1} \circ c_1 = d_2^{-1} \circ d_1.$$

Both sides are arrows of the framed chart, so equality of their scalars
suffices by `chartLabel_injective`. The pullback calculation includes
the pseudofunctor comparisons. Full faithfulness of the descent functor
for the unframed stack gives a unique global arrow. The resulting
criterion is `existsUnique_mapLift`.

## Application to the frame torsor

Take the cover to be the frame torsor of $Q$, the first lift to be its
universal lift, and the second to be its image under the given quotient
arrow. Compatibility with the maps to the rigidified group gives equality
of framed classes. Equivariance preserves the unique scalar relating any
two points, as shown by `frameDifference_transport`. This verifies the
overlap condition. The universal lift detects equality of the resulting
morphisms of frame schemes, giving `existsUnique_mapFrameSpace` and full
faithfulness. Essential surjectivity is a separate assertion about objects.

# Forgetting the frame on classes

Consider the rigidification in Ngô, *Le lemme fondamental pour les algèbres
de Lie*, §4.5.6 and Proposition 4.5.7. Fix a parameter over a field and a
mark. Suppose that the fppf sheaf of **unframed** torsor classes on the
specialized curve has a model `P : UnframedPicardRepresentation`.
This module derives a projection without assuming representability of
framed classes.

`Framing.underlyingPoint` forgets the frame and takes the point of `P`
classified by the underlying torsor, using the equivalence `onFramedTest`
for the two constructions of the curve. Full faithfulness and invariance
of the classifying point under isomorphism give independence of the
chosen preimage. The restriction comparison proves naturality. Passing to
isomorphism classes gives `Framing.classProjection`.

This map is fppf locally surjective. First lift a given point locally to
an ordinary torsor by the defining property of `P`. Its restriction to
the mark is a torsor, so its total space covers the parameter scheme in
the fppf topology. On that cover its tautological point furnishes the
required frame.

For affine, flat, locally finitely presented coefficients,
`Framing.projectionHom` expresses this map as a natural family of group
homomorphisms. The proof compares a contracted product on the specialized
curve with one in the framed model using the change of pullback order
and the isomorphism between the underlying products.

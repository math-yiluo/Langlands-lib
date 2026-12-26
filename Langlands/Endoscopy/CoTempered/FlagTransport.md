# Transport along the two chains of parabolics

In the upper rectangle of AGIKMS, Theorem 6.5.1, Steps 1 and 2, products of Weyl operators use conjugation of the normalized operators between parabolics with the same Levi. This module derives a composition rule for the data needed by `FlagLiftProducts.Move.comp`. It uses literal representatives and a common inducing vector space.

A `Transport` pulls every flag in the target set back to a flag in the source set. On these flags it intertwines the two same-Levi families by left translation. `naturalAt_iff` expresses the operator identity in terms of ordinary values of sections. In `Transport.comp` the proof pulls two final flags back to the middle vertex, then expresses conjugation by the product as successive conjugations. The intermediate section is left translation by the first lift. Evaluation of the composite uses $(hg)^{-1}x=g^{-1}(h^{-1}x)$. The equality of transported actions follows from the literal lift product.

`Transport.four` constructs all four product witnesses from six transports, identifications of the individual arrows, and equality of the two products of representatives and of scalars. A move between fixed models is determined by its representative, so the two direct values agree. This version allows coincident induced modules at different vertices. `systemOfModels` also gives a system closed under composition when a model is assigned to each object.

Same-Levi multiplicativity on the chosen flag sets, conjugation, and identification of each individual arrow are inputs. This construction does not establish those analytic facts or regularity at the specialized point.

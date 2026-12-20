# Exact component functors for smooth representations

Suppose `P` satisfies `Renard.IsCategoryDecomposition`. Every smooth
representation has a coproduct decomposition by objects of `P i`, and
all morphisms between different components vanish. No finiteness of
the index set is required.

`SmoothRep.blockFunctor hP i` uses the $i$-th component of a chosen
decomposition. Write $u_X$ for its inclusion and $p_X$ for its projection.
For $f:X \to Y$ the component map is $p_Y f u_X$. Orthogonality, in the
form `comp_cofanComponent`, implies that $u_Y p_Y f u_X = f u_X$. This
proves composition and naturality of the inclusions. Naturality of the
projections follows from that of the associated `centralProjector`.
Bilinearity of composition gives additivity and complex linearity.

The inclusion identifies this functor with the identity on objects in
`P i`, and the functor gives a zero object on every other component.
These follow from the values of the central projector on the blocks.
Finite length passes to this retract. Exactness follows on underlying
vectors for arbitrary short exact sequences. Test injectivity and the
vanishing composite by including in the original sequence. To lift
vectors under the surjection or vectors in its kernel, first include,
then lift in the original sequence and project back.

This is a categorical construction from `DecompositionCentralProjectors`.
It provides the functorial support extraction used to assemble functors
specified on individual supports, as in AGIKMS v3, Appendix B, §§B.1–2.

# Transporting a stabilizer Lie vector on the cameral cover

The first part of Ngô, *Le lemme fondamental pour les algèbres de Lie*,
Lemma 3.5.4, p. 45, transports the Kostant vector between the Lie algebras
of two centralizers. This construction uses the description by the root
subgroup in Proposition 2.4.7, pp. 36–37.

For a map of framed cameral covers from the parameter $d$ to the parameter
$c$, `CameralFrameMap.pullTangent` sends the identity kernel of the root
realization at $c$ to that at $d$. Apply `pull` on the infinitesimal
thickening and use its naturality at the zero section. Restriction to a
new test commutes with transport because the square of projections from
the two thickenings commutes. `eval_pullTangent` computes character values
on further tests of the thickening.

When the root realization is the stabilizer of a section $\epsilon$,
`vector` includes the transported tangent in the ambient Lie algebra and
reads it back through the Lie chart. `vector_naturality` gives its
restriction formula. Suppose the original tangent represents
$\epsilon(c)$. On a test where the parameters agree and the frame map is
the identity on all further tests, it is the identity in particular on
the thickening. Thus the restricted tangent is unchanged, and
`vector_reduction` gives equality with the original section on that test.
Equality of the invariant away from this test is a separate question.

# Descent through embeddings in the compact picture

`MeromorphicFamily.exists_factorThrough_embedding` concerns entire numerators of
intertwining families. Suppose an embedding acts by one linear map on the compact
charts and contains the numerator's image on a nonempty open set. If the
ambient target blocks are admissible, the family descends through the embedding
with the same denominator.

The proof takes a linear left inverse of the composition of the embedding and
compact restriction at the zero parameter. Changing exponents preserves compact
restriction, so the resulting chart projection fixes every embedded vector at
every parameter. On any fixed compact restriction the numerator has
finite-dimensional chart range by `CompactFamilyRange`. Interpolation expresses
its image under a linear map in terms of finitely many entire chart evaluations.
The identity theorem therefore extends the projection identity from the open
set to all parameters. The left inverse gives the descended numerator.
Injectivity of the embedding gives its Lie algebra and compact group
equivariance. A projection onto actual compact restrictions extends its
numerator chart to all chart inputs.

`exists_align_embedding` uses the same fixed compact restriction to align two
embeddings whose images agree at a single parameter. Changes of exponents
transport that image equality to every parameter. Composing one embedding
with a left inverse of the other gives the required automorphism, and the
common image gives its surjectivity. `MeromorphicFamily.precompose_chart`
implements precomposition by a family given by one fixed map on the charts.

This is the analytic descent step used when comparing the normalized operator
of segment quotients with the restriction of the operator on all the segment
factors in Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci.
ÉNS 22 (1989), §I.10, p. 639. Its formulation in terms of entire numerators and
compact charts is internal to the Library.

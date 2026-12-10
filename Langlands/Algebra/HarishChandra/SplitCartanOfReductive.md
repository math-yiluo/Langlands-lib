# Split Cartans of complex reductive Lie algebras

The proof uses the Lie algebra equivalence between a reductive algebra and
the product of its center with its derived ideal. The center lies in the
given Cartan by self-normalization. Intersecting the Cartan with the derived
ideal preserves nilpotence. This intersection is self-normalizing in the
derived ideal because the central component of every element commutes with
it, so it is a Cartan there.

The derived ideal has nondegenerate Killing form. Mathlib gives semisimple
adjoint action of its Cartan, so generalized root spaces agree with weight
spaces and their sum spans the derived ideal. The Mathlib root-space theorems
give the zero space, the dimensions of the nonzero spaces, the normalized
\(\mathfrak{sl}_2\) triples and reducedness. The abelian center contributes
only the zero weight space. `IsSplitCartan.pi` combines these two factors
and `IsSplitCartan.map` transports the result along the Lie equivalence.

The semisimple Cartan and root-space results are in Humphreys,
*Introduction to Lie Algebras and Representation Theory* (1972), §15.3,
printed p. 80, and §§8.1–8.4, printed pp. 35–39.

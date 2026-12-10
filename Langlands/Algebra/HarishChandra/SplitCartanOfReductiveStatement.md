# Split Cartans of complex reductive Lie algebras

`SplitCartanOfReductiveStatement` concerns a finite-dimensional complex Lie
algebra with central radical and a nilpotent, self-normalizing Cartan
subalgebra. It asserts the root-space decomposition with zero weight space
equal to the Cartan, abelianness of the Cartan, one-dimensional nonzero
root spaces, the normalized \(\mathfrak{sl}_2\) triples, and reducedness.
These are the conditions of `IsSplitCartan`.

Humphreys, *Introduction to Lie Algebras and Representation Theory* (1972),
§15.3, p. 80, identifies Cartan subalgebras of a semisimple Lie algebra
with maximal toral subalgebras. Sections 8.1–8.4, pp. 35–39, give the
root-space properties there. For a reductive algebra, the center belongs
to every Cartan because it normalizes every subalgebra. Splitting off the
center extends the zero weight space by that central summand. The nonzero
root spaces and their triples lie in the semisimple summand.

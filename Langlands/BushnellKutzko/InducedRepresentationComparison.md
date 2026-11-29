# Extracting an extension from an inducing comparison

Bushnell–Kutzko (1993), (5.1.14)–(5.1.17), finds the intermediate
extension over a Heisenberg subgroup by restricting an induced
representation containing the transferred simple character. The
result here takes the occurrence on the common subgroup, uniqueness
of the irreducible representation above the transferred constituent,
the self-intertwining inclusion, and the induced degree equality
as hypotheses.

In the form with intertwining at the identity, Mackey decomposition gives
a nonzero map into the restricted coinduction. To locate its image,
decompose the restriction over the larger subgroup as an
internal direct sum of simple submodules. Some coordinate of a
nonzero image vector is nonzero. Projection onto that coordinate
gives a simple summand whose restriction receives the transferred
constituent. An equivalence supplied by the uniqueness hypothesis
then gives a split copy on the original carrier. The induced degree
argument constructs the intermediate extension and identifies its
coinduction with the original coinduced representation.

## Statements

- `exists_simple_summand_receiving_intertwiner`: a nonzero map from a representation of
  `L ≤ G` into the restriction of a semisimple representation `π` of `G` has a nonzero
  component into the restriction of some simple summand `S` of `π`, with a `G`-equivariant
  retraction of `π` onto `S`.
- `exists_extension_of_inducing_comparison_of_map`: let `L ≤ H ≤ A` and `P` be subgroups of
  `G`, with `A` and `P` of finite index. Let `η` and `σ` be finite-dimensional complex
  representations of `H` and `P`, and suppose a representation `α` of `L` maps nontrivially
  into the restriction to `L` of `Ind_P^G σ`. Suppose further that the restriction of
  `Ind_P^G σ` to `H` is semisimple,
  every irreducible subrepresentation of it receiving a nonzero map from `α` is equivalent to
  `η`, every element intertwining `η` with itself lies in `A`, and
  `[G : P] dim σ = [G : A] dim η`. Then `η` extends to a representation `κ` of `A` on the same
  space with `Ind_P^G σ ≅ Ind_A^G κ`.
- `exists_extension_of_inducing_comparison` uses a finite-dimensional `α` and intertwining
  by the identity between `α` and `σ`. Mackey theory gives the nonzero map required for
  `exists_extension_of_inducing_comparison_of_map`.

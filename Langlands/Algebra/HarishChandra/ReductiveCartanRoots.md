# Cartan root spaces of a reductive Lie algebra

`cartanRootDecomposition` transfers the Cartan root-space decomposition from
the semisimple derived ideal to a reductive Lie algebra over an algebraically
closed field of characteristic zero. It uses `centerProdDerivedEquiv` to
split the Lie algebra as a product. Self-normalization puts the center inside
the Cartan and shows that the intersection with the derived ideal is a
Cartan of that ideal.

The projection to the derived Cartan lifts ordinary weights and their
eigenvectors. In a nonzero weight space, the eigenvector equation forces the
central component to vanish and determines the weight from its restriction
to the derived Cartan. This identifies the nonzero weight spaces with those
of the derived ideal. The zero weight space is the Cartan itself. Mathlib's
semisimple root-space results then give one-dimensionality, normalized
opposite-root brackets and reducedness. The semisimple ingredients are the
root-space decomposition and root-string arguments of Humphreys,
*Introduction to Lie Algebras and Representation Theory*, §§8–9.

`CartanRootDecomposition.exists_weightBasis` collects bases of the ordinary
weight spaces in their internal direct sum. The indices over a nonzero
weight form a singleton by one-dimensionality. The linear forms attached
to the basis vectors are `LieModule.Weight.toLinear`.

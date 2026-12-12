# Proof of the dichotomy for a minimal twisted layer

`twistedGKLayer` uses well-foundedness to choose a minimal nonzero jointly invariant
subspace \(U\). If it is the whole space, every nonzero invariant subspace is the whole
space by minimality, so the module is simple.

Otherwise \(U\cap I(U)=0\). A nonzero intersection would equal \(U\) by minimality,
and involutivity would imply \(I(U)=U\), contradicting the hypothesis on invariant
subspaces of the twist. The sum \(U+I(U)\) is nonzero and preserved by \(I\), so
it is the whole space. These two equalities give complementary subspaces.

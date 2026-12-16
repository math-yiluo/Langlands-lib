# Descent over the coefficient algebra

Let $G$ be an affine group scheme over $k[[t]]$. For a faithfully flat map
$A \to B$ of commutative $k$-algebras, write $D=B\otimes_A B$. The statement
`Langlands.GroupScheme.Loop.FaithfullyFlatDescentStatement` says that the
following two diagrams of sets are equalizers.

$$
G(A[[t]]) \longrightarrow G(B[[t]]) \rightrightarrows G(D[[t]]),
\qquad
G(A((t))) \longrightarrow G(B((t))) \rightrightarrows G(D((t))).
$$

The parallel arrows apply the two tensor factor inclusions to coefficients.
Their composites from $A$ agree by functoriality. The statement requires
existence and uniqueness of a preimage for each point on which the two arrows
agree. In particular the tensor product here is formed **before** taking
series. There is no flatness hypothesis on the induced series maps.

This auxiliary statement concerns the two groups appearing in the coset
description in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §3.1,
pp. 38–39. Its origin is faithfully flat descent of individual coefficients,
together with the description of points of an affine scheme by maps on
coordinate algebras. Descent of the coset presheaf is a separate question.

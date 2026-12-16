# Pullback of a fixed Weil comparison

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §2.4 and
Proposition 3.8.2 on p. 48, uses the comparison with the fixed part of
a restriction of scalars on the base of the Chevalley map and on a disc.
This module constructs the scalar extension needed to pass between
these settings, for general rings.

Take commutative \(R\)-algebras \(S,B\), a group \(W\) acting on \(B\)
over \(R\), and an additive group \(X\) with integral \(W\)-action.
`baseAction` acts on \(S\otimes_R B\) through the second factor. On
every commutative \(S\)-algebra \(A\), the cancellation isomorphism

\[
  (S\otimes_R B)\otimes_S A\longrightarrow B\otimes_R A,\qquad
  (s\otimes b)\otimes a\longmapsto b\otimes sa
\]

intertwines the two actions, as proved on pure tensors in
`tensorEquiv_act`. Composing homomorphisms from \(X\) into the units
with this map gives `cancelHom`. Composing with its inverse gives
the inverse in `cancelEquiv`. Naturality of tensor cancellation then
gives `baseIso`, oriented from the restricted points to those for the
pulled-back cover. This argument uses no exactness assumption on taking
invariants.

For a comparison \(j\) from the affine points of an \(R\)-group scheme
to the fixed Weil points, `baseComparison` first applies
`AffinePointComparison.scalarIso`, then the restriction of \(j\), then
`baseIso`. For any further \(S\)-algebra \(F\), restriction to
\(F\)-algebras along the two successive ring maps agrees with restriction
along their composite. Thus `isIso_baseComparison` proves invertibility
on these tests whenever \(j\) is invertible there.

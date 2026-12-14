# Adelic assembly by conjugacy of a primitive operator

`virtualAdelicField` uses an initial linear identification to transport the
action to $F\otimes_{\mathbb Q}M$, where $F$ denotes the away adeles.
`conjugateField` compares the transported action with multiplication on a
generator of a power basis. Equality after conjugation on this element
suffices by `PowerBasis.algHom_ext`. If the generator is zero this equality
is automatic. Otherwise both operators are units.

`virtualProjectiveEnd` identifies the endomorphism algebras with scalar
extensions of $\operatorname{End}_{\mathbb Q}(M)$. At each retained place,
`localConj` restricts the given projection to $1\otimes M$ and extends
linearly to the local field. The resulting local endomorphism is surjective
by the scalar compatibility and surjectivity of the projection. Thus it is
invertible. Evaluating endomorphisms commutes with their action on tensors,
so the local endomorphism conjugates the two local operators.

`adelicConj` transports these conjugacies to the finite completions.
`VirtualAway.isConj_of_adelic` reduces to all places, where
`isConj_adelic_of_local_isConj` applies in the power basis chart. Indeed the
characteristic polynomial of multiplication by the generator is its separable
minimal polynomial. Transporting the resulting conjugator to an automorphism
of the tensor product gives the desired change of basis.

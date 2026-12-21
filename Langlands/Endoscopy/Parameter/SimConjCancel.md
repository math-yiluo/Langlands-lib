# Cancelling a common block under simultaneous conjugacy

`Langlands.Endoscopy.Parameter.SimConjCancelStatement` states that a common block can be
cancelled from simultaneously conjugate block sums:

> Let `A : X → Matrix m m ℂ`, `B : X → Matrix n n ℂ` and `Q : X → Matrix k k ℂ` be families of
> square complex matrices indexed by a type `X`, with finite index types `m`, `n`, `k`. If the
> block-diagonal families `t ↦ fromBlocks (A t) 0 0 (Q t)` and
> `t ↦ fromBlocks (B t) 0 0 (Q t)` are simultaneously conjugate (`SimConj`, from
> `Langlands.Endoscopy.Parameter.BlockConjugacy`), then `A` and `B` are simultaneously
> conjugate.

Here `SimConj A B` means that there are a bijection `e : n ≃ m` and an invertible matrix `P`
with `P * A t = reindex e e (B t) * P` for every `t`. The statement is universe-polymorphic in
the indexing type `X` (universe `x`) and in the three index types (a common universe `v`).
This file states the result and does not prove it.

## Mathematical content

A family `A : X → Matrix m m ℂ` is the same thing as a representation of the free associative
algebra `ℂ⟨X⟩` on `ℂ^m`, the generator `t` acting by `A t`. Two families are simultaneously
conjugate exactly when the two representations are isomorphic: the matrix `P` is an
isomorphism of representations after the identification `e` of the index sets. The block sum
`fromBlocks (A t) 0 0 (Q t)` is the direct sum of the representations given by `A` and `Q`.

The statement is therefore the cancellation property of finite dimensional representations:
`V ⊕ U ≅ W ⊕ U` implies `V ≅ W`. It follows from the uniqueness part of the Krull–Schmidt
theorem, P. Etingof et al., *Introduction to Representation Theory*, Theorem 3.8.1 (p. 51):
a finite dimensional representation decomposes into indecomposable representations uniquely up
to isomorphism and the order of the summands. Decomposing `V`, `W` and `U` into indecomposable
summands, the two decompositions of `V ⊕ U ≅ W ⊕ U` show that the multisets of isomorphism
classes of indecomposable summands of `V` and `U` together and of `W` and `U` together agree, so
those of `V` and of `W` agree, and `V ≅ W`.

The theorem in the book is stated for representations of an algebra over an algebraically closed
field, here `ℂ`. Its proof uses only that the representations are finite dimensional. Where an
algebra of finite dimension is wanted, replace `ℂ⟨X⟩` by its image in the endomorphisms of
`V ⊕ W ⊕ U`: this image is finite dimensional, and its representations on `V`, `W`, `U` and
their direct sums have the same subrepresentations, direct sum decompositions and
homomorphisms as those of `ℂ⟨X⟩`.

When `X` is empty the statement says only that `m` and `n` have the same cardinality, which
follows from comparing the sizes of the two block sums.

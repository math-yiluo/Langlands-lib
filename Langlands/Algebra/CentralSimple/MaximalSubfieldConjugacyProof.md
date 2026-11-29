# Conjugacy and self-centralization of maximal subfields

`Langlands.CentralSimple.maximalSubfieldConjugacy` proves the imported
[`MaximalSubfieldConjugacyStatement`](MaximalSubfieldConjugacyStatement.md) in every universe.
Given the two injective embeddings over `K` that agree with the specified `E`-actions, it
constructs a conjugating unit of `K ⊗[F] B` and shows that every element commuting with the
first image belongs to that image.

## The regular module and its summands

Write `A = K ⊗[F] B` and `n = [P : E]`. Separability in the tower `F ⊆ E ⊆ P` makes
`K ⊗[F] P` finite étale over `K`, so the proof identifies it with a finite product `∏ᵢ Lᵢ`
of fields. Each `Lᵢ` is also an `E`-algebra by composing the tensor inclusion of `E` with the
coordinate projection. Under an embedding `f`, right multiplication by the images of the
coordinate idempotents `eᵢ` decomposes `A` into the summands `Vᵢ = A f(eᵢ)`. The coordinate
field `Lᵢ` acts on `Vᵢ` by right multiplication, and `B` acts by left multiplication. These
actions agree on `E` by the compatibility hypothesis and the centrality of the image of `E`
in `A`. They give a representation of `Lᵢ ⊗[E] B` on `Vᵢ` by `Lᵢ`-linear endomorphisms.

The representation is injective because `Lᵢ ⊗[E] B` is simple by scalar extension and
`Vᵢ` is nonzero by injectivity of `f`. Comparing the dimension `n²` of the tensor product
with that of the endomorphism algebra gives `dim_{Lᵢ} Vᵢ ≥ n`. The tower dimension formulas give
`dim_K A = n · dim_K (∏ᵢ Lᵢ)`. Since `dim_K A` is the sum of the dimensions of the summands,
every bound `dim_{Lᵢ} Vᵢ ≥ n` is an equality. Each representation is therefore surjective too.

## Conjugacy and the centralizer

For each `i`, the summands for `g` and `f` are modules over the same simple artinian algebra
`Lᵢ ⊗[E] B`. Their equal dimensions give equal multiplicities of the unique simple module,
so they are isomorphic. The proof assembles the isomorphisms into a `K`-linear equivalence
`Φ` of `A`. It commutes with left multiplication by `B` and, by tensor induction, with left
multiplication by `A`. Thus `Φ` is right multiplication by the unit `u = Φ(1)`. The
component isomorphisms preserve the coordinate field actions, so `Φ(g(y)) = u f(y)`.
This gives `g(y) = u f(y) u⁻¹`.

If `x` centralizes the image of `f`, right multiplication by `x` is an `Lᵢ`-linear
endomorphism of each `Vᵢ` and commutes with the representation of `Lᵢ ⊗[E] B`. Surjectivity
puts this endomorphism in the center of the full endomorphism algebra, where it is a scalar
`cᵢ ∈ Lᵢ`. Evaluating at `f(eᵢ)` and summing over the coordinates shows that `x` is the
image of `(cᵢ)ᵢ`.

Prasad and Rapinchuk use the corresponding conjugacy and centralizer facts over a field in
§3, p. 10, in the proof of Proposition 3.1. Their footnote 1 derives conjugacy by Hilbert 90.
The Lean proof uses the simple module argument above. [Prasad–Rapinchuk, arXiv:0806.0596v5](https://arxiv.org/abs/0806.0596v5)

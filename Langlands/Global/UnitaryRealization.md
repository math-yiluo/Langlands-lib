# Matrices over a quadratic field in base-field coordinates

`Langlands.Global.UnitaryRealization` works in the namespace
`Langlands.Global.UnitaryMatrixModel`. It gives the linear algebra for
writing a unitary matrix model over the ground field. Its inputs are
fields `F` and `L`, an `F`-algebra structure on `L`, an `F`-basis
`β` of `L` indexed by `Fin 2` and a matrix size `d`. The constructions
also allow `d = 0`.

## Image of the matrix algebra

Write `M(a)` for the matrix of left multiplication by `a ∈ L` in the
basis `β`. The `F`-algebra homomorphism `realize β d` replaces `Xᵢⱼ`
by the block `M(Xᵢⱼ)`, using the order `Fin d × Fin 2`. It is the
composition of the entrywise algebra map with Mathlib's block matrix
equivalence `Matrix.compAlgEquiv`. Injectivity of the left regular
representation gives both `realize_injective` and
`realize_block_eq_iff`, which tests equality of a single entry by
equality of its entire block.

`exists_realize_eq_iff` identifies the image with the simultaneous
commutant of the realizations of `β 0` and `β 1` as scalar matrices.
Indeed, each block of a matrix in this commutant commutes with
multiplication by every element of `L`, by expanding in the basis.
An `F`-linear map `f` with this property satisfies `f(x) = x f(1)`.
This is the argument of `exists_leftMulMatrix_eq`, applied block by
block. Conversely, scalar matrices commute with all matrices over `L`.

`unrealize β d` applies each block to the coordinate vector of `1`
and takes the corresponding element of `L`. The module proves that
this is a left inverse on all matrices over `L` and a right inverse
on the commutant (`unrealize_realize`, `realize_unrealize`).

## The trace of the sesquilinear form

Fix an `F`-algebra automorphism `σ` of `L` and a `d × d` matrix `J`
over `F`. Define

\[
T_{kl}=\operatorname{Tr}_{L/F}(\beta_k\,\sigma(\beta_l)).
\]

This is `traceGram β σ`. If `B` is the ordinary trace matrix and `S`
is the matrix of `σ`, then `T = B S` by `traceGram_eq`. For a separable
extension `realize_isometry_iff` gives

\[
\operatorname{realize}(g)^t(J\otimes T)\operatorname{realize}(g)
 =J\otimes T
\quad\Longleftrightarrow\quad
g^t J_L\,\sigma(g)=J_L,
\]

where `J_L` is the base change of `J`. Here `σ` acts entrywise on
the right input to the form. Neither invertibility of `g` nor
nondegeneracy of `J` is a premise.

The proof uses `M(a)ᵗ B = B M(a)` and `S M(a) = M(σ(a)) S` to express
each block on the left as `B M(z) S` for the corresponding entry `z`
of `gᵗ J_L σ(g)`. The comparison matrix has blocks of the same shape
with `z` from `J_L`. The reverse implication in the displayed formula
follows by substitution. The forward implication cancels `B` and `S`
and uses injectivity of `M`. Separability is used for invertibility of
`B`. These are matrix identities over fields. Identification of a
global group scheme or its local points requires additional data.

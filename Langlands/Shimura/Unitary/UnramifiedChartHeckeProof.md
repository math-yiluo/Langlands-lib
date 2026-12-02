# Commutativity of the Hecke algebra of a standard unramified chart level

`unramifiedChartHeckeCommutative` proves
`UnramifiedChartHeckeCommutativeStatement σ n`. For the CM extension `K / E`,
the ring `A` with its scalar towers, and the involution of the second kind `σ`,
the theorem applies at each rational place `p` where `K` is unramified and to
each standard chart `c : UnramifiedChart σ p n`. It proves `a * b = b * a` for
all `a` and `b` in `LevelHeckeAlgebra R c.level` and every commutative ring `R`.
The fields `E` and `K`, ring `A`, and coefficient ring `R` have independent
universes. The ring `A` carries `E`-, `K`-, and `ℚ`-algebra structures with
the scalar towers `IsScalarTower ℚ E A` and `IsScalarTower ℚ K A`.

## Proof

Write `L = c.level` and let `θ` be the involution transported to the chart
coordinates. For a point with matrix coordinates `X` and multiplier `μ`, the
similitude equation is `X θ(X) = μ I` at every place above `p`, with the scalar
mapped into the completion. The chart equivalence transports the defining
point condition to this equation. Its inverse recovers a point from any
matrix unit and multiplier satisfying the equation. Invertibility of `X` and
centrality of the scalar also give `θ(X) X = μ I`. Coordinatewise transpose
commutes with `θ` by the entry formula for the chart. Thus transposing `X` and
retaining `μ` defines an involutive anti-automorphism `ι` of the point group.
The matrices of the point and its inverse are transposed, so `ι` preserves `L`.

The proof produces a point with diagonal coordinates in every double coset.
On an orbit of two distinct conjugate places, `Cartan.exists_cartan` is applied
at one place. The rational prime is a uniformizer there by the ramification
index hypothesis. An integral general linear factor is inserted at that place
and its inverse adjoint at the conjugate place. In the product of matrix
algebras, if `Y` denotes the inserted matrix with identity elsewhere, the
extended factor is `Y θ(Y⁻¹)`. Its two factors are supported at distinct
places, so the extended factor is an isometry. It and its inverse are integral
by the integral-entry hypothesis on the chart maps. It therefore comes from
an element of `L` with multiplier `1`. Diagonality at the chosen place makes
the adjoint diagonal at the conjugate place. The similitude equation then
makes the matrix itself diagonal there, since the nonzero scalar on the
diagonal forces all the diagonal entries of the adjoint to be nonzero.

At a fixed place, the chart map becomes a field endomorphism after identifying
its source and target completions. For `n > 0`, evaluating `θ² = 1` on a matrix
entry shows that this endomorphism is involutive. It preserves the valuation
ring by the chart hypothesis. The index reversal on `Fin n` has at most one
fixed index. The theorem `antidiagonalCartan` thus gives integral isometries on
the two sides that diagonalize the matrix at this place. Extending them by
identity at the other places gives multiplier-one elements of `L`.

Induction over the finite set of places applies these operations one orbit at
a time. The factors have identity coordinates outside their own orbit, so
already diagonal coordinates stay diagonal. In size zero every coordinate
matrix is diagonal from the outset and both factors can be the identity.

For any point `g`, take `a,b ∈ L` such that `a g b` has diagonal coordinates.
The anti-automorphism fixes `a g b`, since its coordinates and multiplier are
fixed. The identity `ι(b) ι(g) ι(a) = a g b` gives `ι(g) ∈ L g L`. Finally,
`LevelHeckeAlgebra.mul_comm_of_antiInvolution` reindexes the finite convolution
sums and uses commutativity of `R`.

## Sources

Tits, *Reductive groups over local fields* (1979), §3.3.3, gives the Cartan
decomposition and Hecke commutativity for a special maximal compact subgroup.
Cartier, *Representations of p-adic groups: a survey* (1979), §4.2, Corollary
4.1, gives the commutativity over `ℂ`. Gross, *On the Satake isomorphism*
(1998), Proposition 2.6, gives the split Cartan decomposition. The proof here
uses the chart equations, the general linear Cartan decomposition, and the
explicit antidiagonal reduction to obtain diagonal representatives, and
compares the coset sums over `R` directly.

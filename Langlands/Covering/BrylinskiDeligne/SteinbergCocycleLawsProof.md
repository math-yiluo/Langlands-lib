# Proof of the algebraic identities for Steinberg cocycles

The module `Langlands.Covering.BrylinskiDeligne.SteinbergCocycleLawsProof`
proves the theorem `Langlands.Covering.BrylinskiDeligne.steinbergCocycleLaws`,
whose type is exactly
`Langlands.Covering.BrylinskiDeligne.SteinbergCocycleLawsStatement.{u, v}`.
The statement is Matsumoto's Proposition 5.7(a)–(d). The proof holds for any
field `F : Type u`, any commutative group `A : Type v` and any
`c : SteinbergCocycle F A`. A Steinberg cocycle satisfies the cocycle identity
(S1), the simultaneous inversion law `c(a,b) = c(a⁻¹,b⁻¹)` together with
`c(1,1) = 1` (S2), and the Steinberg relation `c(a,b) = c(a,(1 − a)b)` for
`a ≠ 1` (S3). The proof uses no hypothesis on the characteristic or the
cardinality of `F`.

The order of the argument is Matsumoto's: first the multiplier identity
`c(a,b) = c(a,−ab)`, then the quotient formula `c(a,b²) = c(a,b)/c(b,a)`, then
the commutator of lifts in the central extension, and last the
transpose-inverse cocycle and the remaining identities of part (a).

## The signed multiplier in the second argument

`SteinbergCocycle.neg_mul_right` proves `c(a,b) = c(a,−ab)`. For `a = 1` both
sides are `1` by `SteinbergCocycle.one_left`. For `a ≠ 1`, the inversion law,
the Steinberg relation for `a⁻¹` and the inversion law again give
`c(a,b) = c(a,(1 − a⁻¹)⁻¹b)`. A second Steinberg relation, now for `a`,
multiplies the second argument by `1 − a`. The product
`(1 − a)(1 − a⁻¹)⁻¹` equals `−a`, which the proof checks in `F` with `ring`.
Taking `b = −a⁻¹` gives `SteinbergCocycle.neg_inv_right`, `c(a,−a⁻¹) = 1`.

## The quotient formula

`SteinbergCocycle.square_right_eq_div` proves `c(a,b²) = c(a,b)/c(b,a)`. The
cocycle identity for `(b, a, −a⁻¹)`, simplified by `c(a,−a⁻¹) = 1` and the
signed multiplier, gives `c(b,a)·c(ab,b) = c(b,b)`. The cocycle identity for
`(a, b, b)` gives `c(a,b)·c(ab,b) = c(a,b²)·c(b,b)`. Cancelling `c(ab,b)`
yields the formula. Swapping the arguments then inverts the value:
`c(a,b²) = c(b,a²)⁻¹`.

## The square symbol and the commutativity criterion

The Library's `NormalizedTwoCocycle.Extension.commutator_eq_inl_div`, from
`Langlands.GroupTheory.CocycleExtensionCommutator`, computes the commutator of
two elements of the extension `c.toCentralTwoCocycle.Extension` as the image
of `c(a,b)/c(b,a)` under the inclusion of `A`, where `a` and `b` are their
images in `Fˣ`. With the quotient formula, the commutator of `x` and `y` is
the image of `c(a,b²)`. Every commutator is thus central, so
`⁅xy, z⁆ = ⁅x, z⁆·⁅y, z⁆`. Applied to the canonical lifts of `a`, `b` and
`d`, this gives `c(ab,d²) = c(a,d²)·c(b,d²)`. Inversion under swapping the
arguments gives multiplicativity in the second variable. If the field values
of `a` and `b` sum to `1`, then `b = 1 − a` and `a ≠ 1`. The Steinberg
relations at the second arguments `b` and `1` give `c(a,b) = c(a,b²)` and
`c(a,1) = c(a,b)`, so `c(a,b²) = c(a,1) = 1`. These three laws define the bilinear
Steinberg symbol `SteinbergCocycle.squareSymbol`, with
`c.squareSymbol a b = c a (b ^ 2)` (`SteinbergCocycle.squareSymbol_apply`).
Its value at `(a, −1)` is `c(a,1) = 1`.

The same commutator formula proves the criterion of part (d). The extension
is commutative exactly when all commutators of lifts are trivial. By
injectivity of the inclusion of `A`, this holds exactly when the square symbol
is trivial.

## The transpose-inverse cocycle

`SteinbergCocycle.transposeInv` is the function `(a, b) ↦ c(b,a)⁻¹`. The
cocycle identity at `(a, b, d)` is the inverse of the cocycle identity of `c`
at the reversed triple `(d, b, a)`. Normalization and the inversion law follow
directly from those of `c`. For the Steinberg relation, the quotient formula
writes `c(b,a)⁻¹` as `c(a,b²)/c(a,b)`. Replacing `b` by `(1 − a)b` leaves the
numerator unchanged, because the square symbol is multiplicative in the second
argument and trivial at `(a, 1 − a)`. It leaves the denominator unchanged by
the Steinberg relation of `c`.

## The remaining identities

Applying the signed multiplier to the transpose-inverse cocycle gives
`SteinbergCocycle.neg_mul_left`, `c(a,b) = c(−ab,b)`. With `t = −ab⁻¹`,
`SteinbergCocycle.inv_swap` combines the two signed multipliers:
`c(a,b) = c(t,b) = c(t,a) = c(b⁻¹,a)`. Then
`SteinbergCocycle.square_left_eq_square_right` proves `c(a²,b) = c(a,b²)`.
It writes `c(a²,b) = c(b⁻¹,a²) = c(a,b⁻²)⁻¹`, and `c(a,b⁻²)` is the inverse of
`c(a,b²)` because the square symbol is a homomorphism in its second argument.

For the transpose-inverse cocycle `d`, the identity `d(a,b²) = s(a,b)` is
`c(b²,a)⁻¹ = c(b,a²)⁻¹ = c(a,b²)`. The identity `s(a,b) = c(a,b)·d(a,b)` is
the quotient formula. If `c` agrees pointwise with a Steinberg symbol, then
multiplicativity in the second argument gives `c(a,b²) = c(a,b)²`. The
quotient formula then gives `c(b,a)⁻¹ = c(a,b)`, so `d = c` and `s = c²`
pointwise.

## Source

H. Matsumoto, *Sur les sous-groupes arithmétiques des groupes semi-simples
déployés*, Ann. Sci. École Norm. Sup. (4) 2 (1969), 1–62. The conditions
(S1)–(S3) are those of Proposition 5.5, printed p. 26. Lemma 5.6, the
definition of Steinberg cocycles and Proposition 5.7(a)–(d) with its proof are
on printed pp. 28–29 (PDF pp. 29–30). The source ID is
`matsumoto-1969-sous-groupes-arithmetiques`, SHA-256
`4ac51e1290e2ab3c633d5a55378eb078f88d824bb3d28aac3585fce0595db5ca`.

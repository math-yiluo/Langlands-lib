# Uniqueness on a positive restricted root ray

For the dual normalizer calculation of Mœglin–Waldspurger I.6.3(13)
we need to recover the indivisible direction from a quotient character.
`Direction` means that pullback along the fixed-to-quotient map is a
positive integral multiple of the indivisible restriction. Assume the
diagram twist preserves the base.

`small_value` lifts the norm coroot to the fixed lattice. Evaluating the
norm character on this lift gives the restriction times the period.
On the quotient side each translated coroot has the same image. The
value there is the period times the Cartan column sum, using
`rootNorm_apply`. Cancelling the period therefore yields a cocharacter
where the restriction takes a value in $\{1,2\}$.

Suppose $m r=n s$ with $0<m<n$. At the cocharacter just found for
$r$, integrality forces $s$ to take value 1 and $r$ to take value 2.
Then $n=2m$, so $r=2s$, contradicting indivisibility. Interchanging the
roles forces equality of the coefficients. `direction_unique` follows
by cancellation on integer functionals. `norm_direction` gives the
relation for the norm character and `Direction.nsmul` preserves it under
positive natural multiples.

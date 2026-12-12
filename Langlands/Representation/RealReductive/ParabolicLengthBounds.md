# Cartan lengths of the Levi and split factors

`Langlands.RealReductive.ParabolicPair.length_separate` supplies a constant
$L>0$ depending on the parabolic data such that for $m\in{}^0(MA)$,
$a=\exp Y$ with $Y$ in the split part, and $n\in N$,

$$
 1+\sigma_{MA}(m),\quad 1+\sigma_G(a)\quad\le\quad L(1+\sigma_G(nma)).
$$

This auxiliary bound for `ConstantTermXiEstimate` follows from the Library's
matrix realization of Cartan length and the parabolic projection.

## Length on subgroups

Polar decomposition expresses $\sigma(g)$ as the square root of half the
involution trace form evaluated on two copies of $\tfrac12\log(g^\dagger g)$.
The ambient algebra and involution are the same in the Levi and zero Levi.
Consequently `length_levi` and `length_zeroLevi` give exact equality with
ambient length. For $z\in MA$ the split coordinate is the orthogonal projection
of this logarithmic vector to the split part. Expanding the nonnegative square
of the orthogonal remainder proves `length_splitCoord`, namely
$\sigma(\exp(\operatorname{splitCoord} z))\le\sigma(z)$.

## Removing the nilradical

Let $Q(g)$ be the maximum of one and the operator norms of the complex regular
matrices for $g$ and $g^{-1}$. The polar radius formula in `CartanLengthProduct`
and finite dimensional norm comparison give
$\exp(\sigma(g)/D)\le Q(g)\le\exp(C\sigma(g))$ for some positive $C,D$.
In the trivial algebra both lengths and matrix norms vanish and $Q=1$.

The algebraic Levi projection sends $zn$ and its inverse to $z$ and its
inverse. Compose a linear left inverse to the faithful matrix representation
with this projection and then the representation. The resulting linear map on
matrices is bounded. Taking a bound $B\ge1$ gives $Q(z)\le BQ(zn)$, including
the inverse term. Apply this inequality to $z^{-1},n^{-1}$ and use invariance
of length under inversion. Taking logarithms yields
$\sigma(z)\le D(\log B+C\sigma(nz))$, hence `length_project` after adding one.

For $z=ma$, the split coordinate is $Y$, so $\sigma(a)\le\sigma(z)$. Apply
`exists_cartanLength_mul_le` to $m=za^{-1}$ to bound $\sigma(m)$ by a constant
times $\sigma(z)$. Combining the bounds gives `length_separate`.

# Interpolation with the ambient regular locus

For a diagonal pencil over finite fields $K/k$, a Levi chart $C$ for a
subsystem $S$ of a based root datum $D$, and a deck action on the Levi datum,
`RegularData` packages linear homogeneous generator coordinates, a regular
split vector over $k$ and a rational auxiliary value over $K$ with a regular
lift acted on by Frobenius through a Levi elliptic element. The lift uses a
finite extension $L/K$.

If the ambient Weyl order is invertible in $k$ and $|D.I|<|k|$,
`RegularData.exists_extension` obtains such data with $[L:K]$ equal to the
order of the Levi Weyl group. Apply `exists_regular_frobenius` to the identity
on $k$ for the split vector. The pencil supplies invertibility of the deck
order, so `exists_linear_of_regular` gives linear coordinates. The root count
bound also holds over $K$, allowing `AuxiliaryValue.exists_extension`.

Suppose now that the diagram actions match up to Levi Weyl elements, the
deck order $n$ is greater than one, $[K:k]>2$, and $n|D.I|<|k|$. For any
fixed jet length $N+1$, `eventually_regularSections` gives sections for all
sufficiently large degrees $m$ and every prescribed twisted jet of that
length at the first marked branch. The generator of weight $d_i$ uses degree
$m d_i$. At the split and auxiliary branches the sections take the specified
generator values. The ambient discriminant is nonzero everywhere on the split
fibre and off the orbit of the first marked branch on the other marked fibre.

Indeed, nonvanishing at the split branch extends along $k\to K$, and at the
auxiliary branch follows after applying $K\to L$ and evaluating on the
regular lift. `DiagonalDiscriminant` extends this to all deck translates and
bounds the total degree by $|D.I|$. The split values satisfy the trivial
twist because they come from $k$. The assertion then follows by applying
`eventually_openSections` to the ambient discriminant. The field-size bound
is used for this interpolation result only.

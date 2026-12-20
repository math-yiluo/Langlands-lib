# Column forms for both signs

`Langlands.UnitaryGroup.epsilonFormOf` takes a field $E$ over a field $F$,
an involutive $F$-algebra endomorphism $c$ of $E$, a sign $\varepsilon\in
\mathbb Z^\times$ and a matrix $J$ on a finite index set satisfying
$J_{ji}=\varepsilon c(J_{ij})$. Its value on columns is

$$
B(x,y)=x^T Jc(y).
$$

It is linear in $x$ and has the symmetry $B(y,x)=\varepsilon c(B(x,y))$.
The proof expands the two sums, interchanges their order and uses the
entrywise hypothesis and involutivity. No nonsingularity is required.

This is an internal extension of `UnitaryGroup.hermitianFormOf` in
`Langlands.Group.Unitary.Classical` to both signs. `epsilonFormOf_one`
proves agreement for a Hermitian matrix. The formulation allows a common
argument for isotropic flags in the symmetric, alternating and unitary
matrix groups. The endomorphism can in particular be the identity.

## Matrix and coordinate tests

`mem_ofForm_iff_epsilonFormOf` proves for any invertible matrix $g$ that
membership in `UnitaryGroup.ofForm c J` is equivalent to preserving $B$
on all pairs of columns. In fact $B(gx,gy)=x^T(g^T Jc(g))c(y)$ by
multiplicativity and additivity of $c$. The defining equation $g^T Jc(g)=J$
suffices, and testing on coordinate vectors recovers the equation entry by
entry.

`epsilonFormOf_single_left` and `epsilonFormOf_single_right` compute the
pairing with a coordinate vector on either side. If row $i$ has just one
nonzero entry in column $j$, then `epsilonFormOf_axis` gives
$B(e_i,x)=0\iff x_j=0$ by isolating the $j$ term in the sum.

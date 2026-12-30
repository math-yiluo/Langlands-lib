# Logarithmic coordinates on a regular centralizer

`TorusGrowth.coordinates` specializes the simultaneous eigenvalue estimate
of `TorusGrowth.log_coordinates` to the representation defining
`rationalHeight`. This is the algebraic part of the torus integral estimate.

For a regular point $x$, the definition of regularity supplies a maximal
torus representing the Lie element centralizer. `CartansProof.torus_eq_range`
identifies the stabilizer with the image of its rational points. Restrict
$\rho$ to this torus and extend scalars to $K=\overline F$. The torus splits
by `toriAreSplit_of_isSepClosed`. The character spaces span by
`iSup_characterSpace_eq_top_of_isSplitTorus`, and `exists_characterBasis`
provides a common basis of character vectors. Evaluate `characterSpace_affine`
at the point over $K$ induced by each rational point. The identity
`rationalMatrix_baseChange_geometricRationalPoint` expresses the matrix in
this calculation as the entrywise image of the original rational matrix.

Use the norm on $F$ from `Stationary.Norms.field_norm`, which equals the
residue-normalized absolute value. Equip $K$ with its spectral norm. The
embedding is isometric, so the two maxima over entries of the matrix and
its inverse give exactly the same height over the two fields.

This yields real coordinates $\ell_i$ on the stabilizer and a constant $C$.
For all $s,t$ in the stabilizer and every rational $k$ one has

$$
\ell_i(t)-\ell_i(s)\le \operatorname{rationalHeight}_\rho(k s^{-1}t k^{-1}).
$$

When $|\ell_i(t)-\ell_i(s)|\le 1$ for every $i$, the height of $s^{-1}t$
is at most $C$. This constant is attached to the fixed representative $x$.

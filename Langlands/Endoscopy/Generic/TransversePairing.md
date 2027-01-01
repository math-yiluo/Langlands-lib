# Orthogonal splitting and triples for the fixed subalgebra

Let $T$ be a Lie automorphism of a finite dimensional Lie algebra in
characteristic zero with central radical. Write $X$ for the range of $T-1$
and $Y$ for its fixed subalgebra. `Transverse.splitting` applies the
kernel–range splitting to the semisimple operator $T-1$.
`movingInverse` inverts $1-T$ on $X$ by finite dimensionality. `onAxes`
restricts a commuting automorphism to both components. The result
`fixedRadical` uses the Killing property of the quotient by the center and
the fixed-subalgebra theorem of `ReductiveLieEquivFixedSubalgebra`.

The projection onto the center along the derived ideal commutes with $T$,
since automorphisms preserve the Killing radical and the derived ideal.
The images of $X$ and $Y$ under this projection therefore split the center.
Give each image the symmetric form with identity matrix in a basis, take
their orthogonal sum, and pull it back along the projection.
`Transverse.pairing` adds this form to the Killing form. Pairing with
central elements detects the central projection, and the radical of the
Killing form is exactly the center. Thus the sum is nondegenerate. It is
Lie invariant because brackets project to zero. Every automorphism fixing
the center pointwise preserves the projection and hence the sum.
The fixed and moving spaces are orthogonal for the Killing form by its
invariance under $T$, and for the added form by construction. Nondegeneracy
on each summand follows by testing against the whole space.

For `fixedTriple` suppose $y$ is a nonzero fixed element with nilpotent
adjoint and an ambient triple $(h,y,w)$. Write $h=x+z$ in the splitting.
Since bracketing with $y$ preserves both summands, $[h,y]=2y$ implies
$[z,y]=2y$. Thus $y$ is in the derived ideal of $Y$. Its adjoint on $Y$
remains nilpotent. The derived-ideal argument of `NullTripleProof` applies
Jacobson–Morozov there and gives a triple inside $Y$.

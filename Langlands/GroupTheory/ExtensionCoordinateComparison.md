# Comparison of central extensions over a finite product

Let \(S_1\) and \(S_2\) be central `GroupExtension`s of \(B\) by an
abelian group \(A\) with kernel inclusions \(i_1,i_2\). Fix an isomorphism
\(B \simeq \prod_i C_i\) for a finite family of groups. For each
coordinate, let \(\ell_{r,i}\) lift its inclusion to the middle group of
\(S_r\). For each \(i,x,y\), the hypothesis `defect` supplies a common
\(a\in A\) such that
\[
\ell_{r,i}(x)\ell_{r,i}(y)\ell_{r,i}(xy)^{-1}=i_r(a)
\qquad (r=1,2).
\]
For \(i\ne j\), `cross` supplies a common \(a\in A\) such that
\([\ell_{r,i}(x),\ell_{r,j}(y)]=i_r(a)\) for \(r=1,2\), with
\([u,v]=uvu^{-1}v^{-1}\). The construction covers unnormalized lifts,
nonabelian coordinate groups, and the empty family of coordinates.

`ExtensionCoordinateComparison.equiv` constructs a `GroupExtension.Equiv`
over the identity maps on \(A\) and \(B\).
`equiv_apply_lift` shows that it sends every prescribed coordinate lift
in the first extension to its counterpart in the second.

The proof uses `baerSumQuotient` after precomposing the second kernel
inclusion with inversion on \(A\). The Baer sum is the fibre product
modulo the diagonal \(a \mapsto (i_1(a),i_2(a))\). Each pair of lifts gives a
homomorphism into this quotient because its multiplication defect is
diagonal. The off-diagonal commutator hypothesis ensures that the
images of distinct coordinate homomorphisms commute. Their finite
product via `MonoidHom.noncommPiCoprod` gives a section of the
projection from the quotient to \(B\). The section equation follows
by checking each coordinate.

The preimage of the section's image is the graph of the comparison.
Its first projection is surjective because a representative
of the section at any base point can be adjusted by a diagonal pair.
It is injective because a graph element whose first coordinate is
\(1\) lies over the section at \(1\). It is therefore a diagonal pair
with trivial coefficient. Composing the inverse of the first projection
with the second projection gives a homomorphism commuting with the
inclusions of \(A\) and projections to \(B\). The constructor
`GroupExtension.Equiv.ofMonoidHom` then gives the equivalence. Each
prescribed pair of lifts belongs to the graph by the section formula
on its coordinate.

`hom_ext` gives uniqueness for homomorphisms to any monoid. The equalizer
subgroup of two homomorphisms agreeing on the kernel and the prescribed
lifts contains the kernel. Its image in the base contains each coordinate
subgroup and hence equals the finite product. Pulling that image back along
the projection recovers the equalizer, which is therefore the whole extension.

This group-theoretic construction is motivated by the restriction to
the torus in the simply connected cover in Gan and Gao, *The
Langlands–Weissman program for Brylinski–Deligne extensions*, §2.5,
printed pp. 198–199 (PDF pp. 216–217). Proposition 2.5 in §2.6, printed
p. 201 (PDF p. 219), computes the image of the simple-coroot sections in
the bisector realization of the torus extension. The abstract
comparison is derived from the Baer sum and the universal property of
the finite product. It takes the coordinate equations as hypotheses.

Source `gan-gao-2018-langlands-weissman-program`, SHA-256
`fabbe056bdec2a5d57a22a0d3ad275640d0343c3f71092a7df427f7ebaebe892`.

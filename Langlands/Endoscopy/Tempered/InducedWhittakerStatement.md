# Whittaker dimensions of the full induced representations

`InducedWhittakerStatement` supplies the dimension calculation used in
`TablePlace.OuterData`. It is a conditional consequence of Whittaker
heredity and the decomposition of an induction on two cosets. It addresses
the count needed for the outer analogue of the argument in AGIKMS,
Appendix D.4. Remark D.2.2 restricts the even orthogonal application of
Theorem D.2.1 to the connected case.

Write $G$ for the full local group, $H$ for its open identity subgroup
and $P$ for the parabolic in the given packet presentation. Assume both
$G$ and $H$ are nonarchimedean. The inducing representation is the
external tensor product of the fixed general linear part and a residual
packet representation. The unipotent datum on the Levi is
$(A\times B,\alpha\boxtimes\beta)$. Assume that the general linear
part has a Whittaker line and that each residual occurrence has at most
one independent Whittaker functional for this datum.

`InducedWhittaker.Cells` records the geometric and topological assumptions
of `BruhatHeredityStatement`, including compactness modulo the parabolic
and the stabilizer conditions on the cells. `InducedWhittaker.Branch`
specifies which group carries this geometry, and requires smoothness of
the inflated actions in that group.

* If $P$ meets the other component, use the cells on $G$ for $(U,\chi)$.
  There must be exactly two distinct generic residual occurrences.
* If $P\le H$, assume $U\le H$ and $G=H\sqcup\epsilon H$ for an
  involution $\epsilon$ preserving $(U,\chi)$. Use the cells on $H$
  for the restricted projection and half modulus. There must be exactly
  one generic residual occurrence.

For each class in the support of the residual packet, the space of
$(U,\chi)$-equivariant functionals on the full normalized induction is
finite dimensional. Its dimension is at most two if $P\le H$ and at most
one otherwise. The sum of these dimensions over the residual packet
**occurrences** equals two. In particular the sum uses the same
multiplicities as the packet operator.

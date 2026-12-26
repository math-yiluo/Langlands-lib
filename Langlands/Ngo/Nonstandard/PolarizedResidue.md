# Residue Galois action on a polarized Tate quotient

Ngô's polarization condition in §7.1.4 identifies the radical of the pairing
on a geometric Tate space with the affine part. The proof of Lemma 7.7.5 uses
the Galois action on the resulting abelian quotient. Here the coefficient
pairing has values in the regular module, so a scalar-valued pairing in
these coordinates is part of the input.

`IsPolarizedResidueQuotient x r` means that the linear map $r:T_{\bar x}\to W$
is onto and its kernel is the left radical of the geometric fibre form of
an alternating coefficient pairing. Given an identification of the Tate
space with this fibre, `of_chevalley` obtains the condition for the map to
the abelian Tate space from `IsTatePolarizationAt` and exactness of the
geometric Chevalley sequence. The hypothesis on the characteristic and the
smoothness and connectedness assumptions are those for the geometric
sequence. A linear equivalence of the target preserves the condition.

When the base has Noetherian underlying space, `rep` is the representation
of the residue Galois group on $W$. Invariance of the pairing and surjectivity
of each Galois operator show that each operator preserves the radical. Thus
$r\rho(g)$ factors through $r$ by the universal property of a surjective
linear map. Applying this factorization to lifts proves the group laws and
uniqueness. In particular, the representation is independent of the pairing
used to verify the radical condition for a given $r$.

`rep_map` gives equivariance of a change of quotient coordinates, including
a change of universe. For restriction along a homomorphism from a local
Galois group, `desc_comp` passes an intertwining formula on the full Tate
space to the quotient. No splitting of $r$ is needed for this descent.

# Length after central coinduction from the refined power tuples

Use \(B,S,C,M,Q,L_C,Z_C,\varphi\) as in `KPPowerIndexEquality`. For a character \(\omega\)
of the ambient centre, `refinedPowerCentralCoinduction` is the Clifford construction
`centralCoind` for \(\varphi:Q\to L_C\) with the character of \(Z_C\) coming from \(\omega\).
It extends a compatible representation of \(Q\) across the centre and coinduces from
\(Z_C\varphi(Q)\) to \(L_C\). Compatibility means that the kernel of \(\varphi\) acts
trivially and that elements of \(Q\) mapping into \(Z_C\) act by the corresponding scalar.

The twist and length results take \(F\) to be a non-archimedean local field in which
the image of \(n\) is nonzero, and the ambient rank to be positive.
Suppose \(\varphi(Q)\) contains the fine determinant-power subgroup, the family of covers
satisfies the torus law, and the pairing \(H\) is skew-symmetric with radical the \(n\)-th
powers. If \(\omega\) restricts to the faithful genuine coefficient character, every
representation of \(L_C\) with this scalar action on \(Z_C\) is genuine.
With the cocycle comparison data for the flattened shape \(C=B.\mathrm{flatten}(S)\)
in the ambient cover, `nonempty_equiv_twist_fineLevi_of_center` applies the twist criterion
`nonempty_equiv_twist_of_le_ker` to characters trivial on \(Z_C\varphi(Q)\).

In the same setting, let \(P\) be an external tensor product of irreducible genuine smooth
representations of the covered refined Levis for the supplied local split topologies.
The cocycle comparison data for each block refinement \(S_i\) are also supplied, and the
centres of the block covers act through specified characters. Suppose \(P|_Q\) is compatible
with \(\varphi\) and \(\omega\).
`exists_repLength_refinedPowerCentralCoinduction_eq` computes the length of its central
coinduction as a natural number \(k\) with
\[
  k^2 = [L_B:Z_B N_B]\,[\widehat G:\widehat Z\widehat N].
\]
The proof uses irreducibility of the external product and
`finiteDimensional_finrank_end_refinedExternal_eq` to obtain the dimension of
\(\operatorname{End}_Q(P|_Q)\). The local-field power-index results give finite index of
\(Q\) in \(M\) and of the fine determinant-power subgroup in \(L_C\). The latter subgroup
contains every commutator. Its containment in \(\varphi(Q)\) gives finite index of
\(Z_C\varphi(Q)\) in \(L_C\). With the fine Levi conjugation lift and the twist criterion,
`Clifford.exists_repLength_centralCoind_eq` gives the square of the length as the fine
centre-power index times this endomorphism dimension. The two index equalities then give
the displayed coarse and block indices.

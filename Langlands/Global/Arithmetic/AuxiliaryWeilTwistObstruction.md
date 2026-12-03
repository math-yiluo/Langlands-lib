# The norm-kernel twist of the auxiliary Weil induction

Let \(K'/K\) be finite and let \(T/K\) be finite abelian, both in the
common algebraic closure of a p-adic field \(K\). Write \(M'\) for the
Galois closure of \(K'T/K\). The inducing character is a continuous
character of \(K'^\times\), read on \(W_{K'}\) through a normalized
reciprocity family. Suppose its restriction to \(W_{M'}\) has stabilizer
exactly \(W_{K'}\) in \(W_K\).

`AuxiliaryWeilTwistObstructionStatement` says that if \(T\) is outside
\(K'\), twisting the induced class by a quasicharacter of \(K^\times\)
whose kernel is \(N_{T/K}(T^\times)\) changes the class in the continuous
exact Grothendieck group. The field and inducing line universes are
independent. The proof derives the obstruction by applying the
identity-double-coset argument associated with Harris's condition (4.12).

1. The finite norm-residue relation identifies the subgroup of norms with
   the kernel of finite Artin reciprocity for \(T/K\). Compatibility with
   Galois restriction then gives \(W_T\) as the kernel of the pulled-back
   Weil character. Since \(M'\) contains \(T\), the twist is trivial on
   \(W_{M'}\).
2. The exact stabilizer gives irreducibility of the induction. An
   irreducible representation and its character twist are isomorphic if
   their exact classes agree, by injectivity of exact realization on
   irreducible basis elements.
3. `twist_trivial_on_inducingSubgroup_of_equiv` would then force the
   twist to be trivial on \(W_{K'}\), giving \(W_{K'} \subseteq W_T\).
   Projection of \(W_{K'}\) is dense in the subgroup fixing \(K'\).
   The subgroup fixing \(T\) is closed. Containment thus extends to the
   fixing subgroups, and taking fixed fields would give \(T\subseteq K'\).

M. Harris, *The local Langlands conjecture for GL(n) over a p-adic field,
n < p*, Invent. Math. 134 (1998), 177–210, proof of Lemma 4.7 around (4.12)
on printed p. 204, registered as `harris-1998-local-langlands`.

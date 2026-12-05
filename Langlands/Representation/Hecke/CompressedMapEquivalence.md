# A compressed map into an irreducible representation and equal fixed dimensions

Module `Langlands.Representation.Hecke.CompressedMapEquivalence`, namespace
`Langlands.Hecke`.

The setting is a topological group \(G\) and smooth complex representations
\((\rho,V)\) and \((\sigma,W)\) of \(G\). For a compact open subgroup \(K\)
write \(V^K\) for the \(K\)-fixed vectors (`fixedVectors`), \(e_K\) for the
normalized average over \(K\) (`Compact.averageMap`) and \(e_K\,g\) for the
operator \(v\mapsto e_K(gv)\) on \(V^K\) (`Jacquet.compressedAction`). No
local compactness, Haar measure or admissibility is assumed.

## Main result

`nonempty_equiv_of_compressed_of_finrank_eq`: let \(\sigma\) be irreducible,
and let \(T:V^K\to W^K\) be a nonzero linear map with
\(T\circ e_K\,g=e_K\,g\circ T\) for every \(g\in G\). Suppose that every
neighbourhood of the identity contains a compact open subgroup \(K'\) with
\(V^{K'}\) and \(W^{K'}\) finite-dimensional of the same dimension. Then
\(\rho\) and \(\sigma\) are equivalent (`Nonempty (ρ.Equiv σ)`).

This is the step "a simple module of fixed vectors comes from a subquotient,
and a dimension count makes the subquotient everything", in the form used to
compare the inductions of a representation from a parabolic and from its
opposite.

## Proof

Write \(\Phi_v:\mathbb C[G]\to V\), \(\sum c_g g\mapsto\sum c_g\,\rho(g)v\),
for the formal combinations of translates (`orbitCombination`, from
`Hecke.CornerDetermination`).

1. *Relations among translates* (`ker_orbitCombination_le_of_compressed`).
   Fix \(b\in V^K\) with \(Tb\neq0\). The averaged translates
   \(c\mapsto e_K\,g'(\Phi_b c)\) form a linear map into \(V^K\)
   (`compressedOrbit`, computed by `coe_compressedOrbit`), and \(T\) carries
   it to the same map for \(Tb\) (`comp_compressedOrbit`). So if
   \(\Phi_b c=0\) then \(e_K\,\sigma(g')\,\Phi_{Tb}c=0\) for every \(g'\). The
   vectors \(w\) with \(e_K\sigma(g')w=0\) for all \(g'\) form a
   \(G\)-stable subspace that does not contain \(Tb\) (take \(g'=1\)), so by
   irreducibility it is zero, and \(\Phi_{Tb}c=0\). Hence
   \(\ker\Phi_b\le\ker\Phi_{Tb}\).
2. *A surjection from a subrepresentation.* Let \(R\) be the
   subrepresentation spanned by the translates of \(b\)
   (`orbitSubrepresentation`, smooth by `isSmooth_subrepresentation`). Step 1
   gives an intertwiner \(\theta:R\to W\) with
   \(\theta(\Phi_b c)=\Phi_{Tb}c\). It is surjective, since the translates of
   the nonzero vector \(Tb\) span the irreducible \(W\)
   (`orbitCombination_surjective`).
3. *Dimension count at one level.* For \(K'\) with \(V^{K'}\) and \(W^{K'}\)
   of the same finite dimension, the inclusion gives an injection
   \(R^{K'}\to V^{K'}\), and \(\theta\) gives a surjection
   \(R^{K'}\to W^{K'}\): a preimage \(x\) of \(z\in W^{K'}\) under \(\theta\)
   averages to \(e_{K'}x\in R^{K'}\) with
   \(\theta(e_{K'}x)=e_{K'}z=z\) (`Compact.averageMap_commute`). The
   dimensions force both maps to be bijective. So every \(K'\)-fixed vector
   of \(V\) lies in \(R\), and \(\theta\) is injective on \(R^{K'}\).
4. *Conclusion.* Every vector of \(V\) and every vector of \(R\) is fixed by
   an open subgroup, which contains such a \(K'\). By step 3, \(\Phi_b\) is
   surjective and \(\ker\Phi_{Tb}\le\ker\Phi_b\). With step 1 the kernels
   are equal, and \(\Phi_b c\mapsto\Phi_{Tb}c\) is a \(G\)-equivariant linear
   equivalence \(V\to W\), built as in
   `nonempty_equiv_of_cornerAction_eq_zero_iff`.

`exists_compressed_of_equiv` transports a nonzero map \(T\) commuting with
the operators \(e_K\,g\) along equivalences of the source and of the target,
using `Jacquet.compressedAction_natural`. `mem_fixedVectors_of_le` records
that a vector fixed by a subgroup is fixed by every smaller subgroup.

## Sources

The argument is the standard one relating smooth representations to the
modules of their fixed vectors over the Hecke algebra; compare
J. Bernstein and A. Zelevinsky, *Representations of the group GL(n,F) where
F is a non-archimedean local field*, Russian Math. Surveys 31:3 (1976),
§2.10. The dimension count replaces the finite-length argument at the end
of the comparison of inductions from opposite parabolics in Kaplan, Lapid
and Zou, Proposition 5.2(5).

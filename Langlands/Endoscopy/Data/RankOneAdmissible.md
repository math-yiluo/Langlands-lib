# Admissibility in simply connected rank one

Let \(K\) be a separable closure of a field \(F\) of characteristic zero.
Let \(G,H\) be smooth affine groups with pinning data over \(K\) as in
`GaloisPinningData`. Write \(S_G,S_H\) for the two pinned tori over \(K\).
Suppose \(G\) is simply connected, \(X_*(S_H)\simeq\mathbb Z\), and fix
an isomorphism of lattices \(\ell:X_*(S_H)\simeq X_*(S_G)\).

For maximal tori \(T_H\subset H\) and \(T\subset G\) over \(F\),
`isAdmissibleEmbedding_of_rankOne` proves the `IsAdmissibleEmbedding`
condition of Langlands–Shelstad, *On the definition of transfer factors*,
§1.3, for **every** \(F\)-isomorphism \(f:T_H\simeq T\) with this fixed
\(\ell\). Compatibility of \(\ell\) with specified embeddings of dual tori
is a separate condition, `IsCompatibleDualTori`.

## Proof

The field \(K\) is algebraically closed. `exists_inner_torus_iso` applies
`maximalTorusConjugacy` to realize \(e_H:S_H\simeq T_{H,K}\) and
\(e:S_G\simeq T_K\) by conjugation. `isConjugatingIso_of_inner` evaluates
the scheme equality on \(K\)-points. The map `pinnedTorusComparison` is
the map on cocharacters induced by \(e^{-1}f_K e_H\). Its composite
with \(e_*\) is \((f_K e_H)_*\). By `rankOne_sign` it equals either
\(\ell\) or \(-\ell\), since an automorphism of \(\mathbb Z\) sends \(1\)
to a unit.

`exists_inverting_normalizer` gives a representative of inversion on
\(X_*(S_G)\). Indeed, `splitSimplyConnectedCorootSpanIndependent` gives
integral generation by coroots. There is a root since the lattice has
rank one, and `coroot_generates_of_rankOne` shows that its coroot alone
generates the lattice. The normalizing point provided by `IsRootDatumOf`
acts by the associated reflection on characters. By transposition it
negates the generating coroot and hence the entire cocharacter lattice.

In the negative case, `exists_rankOne_conjugatingIso` precomposes \(e\)
with this torus automorphism and multiplies the conjugating point on
the right by its representative. The resulting map satisfies
\((f_K e_H)_*=e_*\ell\) with the original \(e_H\). This also proves the
version with a prescribed identification \(e_H\) on the endoscopic side.

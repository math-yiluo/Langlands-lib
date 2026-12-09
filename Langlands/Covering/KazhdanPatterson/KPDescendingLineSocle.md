# The socle of the induction of a centered descending line

## Main result

`descendingLine_socle_of_tensor`: let \(\rho\) be an irreducible quasicuspidal genuine representation
of the Kazhdan–Patterson cover of rank \(r>0\) whose central character has norm \(|\det|^{-c_0}\), let
\(t>0\) be such that some metaplectic tensor product of \((\rho,\rho\nu^t)\) has reducible normalized
induction, and let the exponents \(b_0-ti\) (\(i<m\)) have mean \(c_0\). For every metaplectic tensor
product \(\tau\) of the descending line \(\rho\nu^{b_0},\rho\nu^{b_0-t},\dots,\rho\nu^{b_0-(m-1)t}\)
(any comparison data, and any compatible character \(\omega_\tau\) of the centre of the ambient
cover, the parameter `ωτ` of the tensor product), the normalized induction of \(\tau\) has an
irreducible socle \(\pi\); \(\pi\) is admissible and unitarizable, its uniform normalized Jacquet
module is again a metaplectic tensor product of the line, and every irreducible genuine
representation embedding in the induction is isomorphic to \(\pi\).

The centering condition makes the line the cuspidal support of a unitarizable (Speh-type)
representation: the exponents are symmetric about the unitary axis once \(\rho\) is twisted to be
unitary.

## Proof

1. *Regularity and the socle.* The lifted \(n\)-th power of a uniformizer acts on the letter
   \(\rho\nu^{b_0-ti}\) by a scalar of norm \(B^{\,b_0-ti-c_0}\) with \(0<B<1\)
   (`kpLineTwist_coverScalarPower_centeredNorm`). Since \(t>0\) the exponents are distinct, so the
   block scalars are distinct; this makes the full Levi central character of the transported cuspidal
   tensor regular (`IsKPUniformRegularCharacter`, through
   `isKPUniformRegularCharacter_of_blockScalarPower_of_isIrreducible`), and
   `kpUniformInduction_isIrreducibleSocle_of_regular`
   gives an irreducible socle \(V\) of the induction, which has finite length.
2. *Adjacent merges and the identity profile.* Separately, every adjacent merge of two consecutive
   letters has reducible induction (`hasReducibleTensorInduction_descending` and
   `not_isIrreducible_kpLeviInduction_adjacentMerge`). By
   `HasKPUniformProfile.adjacent_lt_of_not_isIrreducible` this forces every Jacquet profile of \(V\)
   to keep each adjacent pair in order, so the identity is the only profile
   (`perm_eq_one_of_adjacent_lt`).
3. *Unitarizability.* The centering makes \(\omega_\tau\), the character of the centre of the
   ambient cover, unitary (the full Levi central character of \(\tau\), used for regularity in
   step 1, need not be: for \(\mathrm{GL}_2\) and \(\nu^{1/2}\otimes\nu^{-1/2}\) it takes the value
   \(q^{-1/2}\) on \((\varpi,1)\)). The prefix
   sums of the centered descending exponents are positive (`sum_range_descendingLine_pos`), which
   give the strict Casselman inequalities on the identity profile. The Casselman criterion,
   applied with the unitary \(\omega_\tau\)
   (`exists_isUnitarizable_of_profileNorms_of_standardCuspidal`), yields an admissible unitarizable
   irreducible \(\pi\) with the same underlying socle.
4. *The single Jacquet word.* With the geometric block scalars of the line and the reducibility of
   every adjacent merge from step 2, `uniformSocle_normalizedJacquet_equiv_of_geometric_levi` identifies
   the uniform Jacquet module of \(\pi\) with \(\tau\). Regularity alone would not suffice: the
   irreducible principal series \(1\times\nu^2\) of \(\mathrm{GL}_2\) has regular data but two words in
   its Jacquet module.
5. Every irreducible genuine subrepresentation of the induction is isomorphic to \(\pi\), the socle
   being irreducible.

When \(t\) is the reducibility exponent of \(\rho\), the line is a segment \(\Delta\) and the socle of
the induction of its descending tensor is \(L(\Delta)\) in the notation of Kaplan, Lapid and Zou,
Proposition 7.2 (p. 1082); the module does not use this identification.

## Sources

- E. Kaplan, E. Lapid and J. Zou, *Classification of irreducible representations of metaplectic covers of the general linear group over a non-archimedean local field*, Representation Theory 27 (2023), 1041–1087. [doi:10.1090/ert/659](https://doi.org/10.1090/ert/659), §6–§7; Proposition 7.2 (p. 1082) for \(L(\Delta)\).
- E. Lapid and A. Mínguez, *On parabolic induction on inner forms of the general linear group over a non-archimedean local field*, Selecta Math. (N.S.) 22 (2016), 2347–2400, Appendix A. Lemma A.4 (p. 47 of the preprint), where unitarity of \(L([-a,a]_\rho)\) for unitary \(\rho\) is used.

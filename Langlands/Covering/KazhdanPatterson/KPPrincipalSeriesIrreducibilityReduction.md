# The irreducibility criterion from its three inputs

The module `Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesIrreducibilityReduction`
proves `kpPrincipalSeriesIrreducibility_of_inputs`. Its hypotheses are the
three propositions of the module `KPPrincipalSeriesIrreducibilityInputStatements`:

- `KPPrincipalSeriesWeylTranslateStatement` (Weyl-translate isomorphisms),
- `KPPrincipalSeriesEndomorphismStatement` (one-dimensional endomorphisms),
- `KPPrincipalSeriesQuotientJacquetStatement` (a nonzero quotient has a
  nonzero Borel Jacquet module).

Its conclusion is `KPPrincipalSeriesIrreducibilityStatement`, Kazhdan–Patterson
Corollary I.2.8. All three are hypotheses: the module proves none of them.

## Auxiliary results

- `map_toSubmodule_le_comap`: an intertwiner maps an invariant submodule to an
  invariant submodule.
- `ObjectRepFiltration.exists_surjective_graded_quotient`: suppose a
  representation \(A\) has a finite filtration \(0=F_0\le\dots\le F_m=A\),
  and \(p:A\to\pi\) is a surjective intertwiner onto a nonzero
  representation. Then for some graded piece \(F_{i+1}/F_i\) there are an
  invariant submodule \(S\ne\pi\) and a surjective intertwiner
  \(F_{i+1}/F_i\to\pi/S\). Take \(i+1\) to be the first index with
  \(p(F_{i+1})=\pi\) (it is positive because \(\pi\ne0\)), and put
  \(S=p(F_i)\). The map descends because \(p(F_i)=S\).
- `SmoothRep.hom_inv_injective`, `SmoothRep.hom_inv_surjective`: the inverse of
  an isomorphism of smooth representations is bijective.
- `continuous_of_isOpen_ker_units`: a homomorphism to \(\mathbb C^\times\)
  with open kernel is continuous.
- `exists_extension_isOpen_ker`: let \(Z\le\Omega\) be subgroups of a
  topological group, with \(\Omega\) commutative and \(Z\) open. A character
  of \(Z\) with open kernel extends to a continuous character of \(\Omega\).
  The extension comes from `CommutatorTwistModel.exists_extend_character`
  (\(\mathbb C^\times\) is divisible). Its kernel contains the image of the
  open kernel of the given character, so it is open.
- `BorelCoverDatum.exists_ne_zero_jacquet_graded`: for a covering Borel datum
  `X`, take an irreducible smooth representation \(\tau_1\) of `X.M` and a
  quotient \(Q\) of \(i_P(\tau_1)\) whose normalized Jacquet module is
  nonzero. Then, for some double-coset representative \(x_i\), there is a
  nonzero intertwiner \(r_P(Q)\to\tau_1\circ\mathrm{Ad}(x_i^{-1})\). The
  Jacquet functor maps \(i_P(\tau_1)\to Q\) onto \(r_P(Q)\), since a
  surjection induces a surjection of coinvariants. The previous filtration
  lemma, applied to the geometric-lemma filtration
  `jacquetObjectFiltration`, gives a surjection from a graded piece onto a
  nonzero quotient \(r_P(Q)/S\). By `jacquetGradedIso` that graded piece is
  \(\tau_1\circ\mathrm{Ad}(x_i^{-1})\), which is irreducible. So the
  surjection is a bijection, and its inverse composed with the projection to
  \(r_P(Q)/S\) is the required intertwiner.

## The main argument

Fix the data of `KPPrincipalSeriesIrreducibilityStatement` and write
\(V=V(\omega')\). Let \(\tau_1\) be the torus representation induced from
\(\omega'\), which is irreducible by `isIrreducible_smoothInduced_lagrangian`.
Let \(X\) be the Borel datum `kpBorelCoverDatum σ D hn`. Then
\(V\cong i_P(\tau_1)\) by `normalizedInductionIso`.

1. By the endomorphism input, the intertwiners \(V\to V\) form a space of
   rank one. Hence \(V\ne0\), and every endomorphism is a scalar multiple
   of the identity.
2. Let \(W\) be an invariant submodule with \(W\ne V\). The quotient
   \(Q=V/W\) (`SmoothRep.quotient`) is genuine and nonzero. By the Jacquet
   input, applied to the quotient map, \(Q\) has a nonzero normalized Jacquet
   module. The carrier of `kpNormalizedJacquet` and that of the normalized
   Jacquet functor of \(X\) are the same coinvariant space.
3. `exists_ne_zero_jacquet_graded`, applied to \(i_P(\tau_1)\cong V\to Q\),
   gives an index \(i\) and a nonzero intertwiner
   \(\psi_1:r_P(Q)\to\tau_1\circ\mathrm{Ad}(x_i^{-1})\). The centre of the
   covered torus acts on \(\tau_1\circ\mathrm{Ad}(x_i^{-1})\) through the
   Weyl twist \(\chi=\) `kpWeylTwist σ (hs i) ω`.
4. The centre \(Z\) of the covered torus is closed and of finite index, hence
   open. \(\chi\) has open kernel, being the composite of \(\omega'\) with a
   continuous conjugation. By `exists_extension_isOpen_ker`, \(\chi\)
   extends to a continuous character \(\omega_2'\) of \(\Omega\). The
   coefficients are central in the cover, so \(\omega_2'\) agrees with
   `ε` on them.
5. Let \(\tau_2\) be the torus representation induced from \(\omega_2'\). By
   `rank_intertwiningMap_smoothInduced` (Stone–von Neumann and Schur), there
   is a nonzero intertwiner
   \(\eta:\tau_1\circ\mathrm{Ad}(x_i^{-1})\to\tau_2\). It is injective
   because its source is irreducible. So \(\eta\circ\psi_1\ne0\).
6. Frobenius reciprocity (`normalizedFrobeniusEquiv`) turns
   \(\eta\circ\psi_1\) into a nonzero morphism \(\Phi:Q\to i_P(\tau_2)\).
   Then \(i_P(\tau_2)\cong V(\omega_2')\) by `normalizedInductionIso`, and
   \(V(\omega_2')\cong V\) by the Weyl-translate input, since
   \(\omega_2'\) restricts to \(\chi\).
7. The composite \(V\to Q\to i_P(\tau_2)\to V(\omega_2')\to V\) is a nonzero
   endomorphism of \(V\) that vanishes on \(W\). By step 1 it is \(a\) times
   the identity with \(a\ne0\), so \(W=0\).

So every invariant submodule is \(0\) or \(V\), and \(V\ne0\): \(V\) is
irreducible.

## Relation to the source

Kazhdan and Patterson (Corollary I.2.8, printed p. 71, PDF p. 38) embed a
nonzero subrepresentation into every Weyl translate and compare Borel
coinvariants through Lemma I.2.7 and Proposition I.2.1. Here the argument
works with the quotient \(V/W\) and maps it back into \(V\). The
endomorphism input then excludes a proper \(W\) also when \(\omega\) is not
regular, where the comparison of coinvariants alone gives no contradiction.

# Regular elementary levels for unitary similitude groups

This module builds, for the local unitary similitude group `C.G` of a
`SimilitudeModel S (r + 1)` and for its closed subgroups of "pattern" type,
a factorized compact open level that satisfies every hypothesis of
`Langlands.Jacquet.IsElementaryTraceLevel` for a regular diagonal element.
`IsElementaryTraceLevel` is the hypothesis of the elementary trace formula
for Jacquet modules (`Langlands.Representation.Jacquet.ElementaryTrace`). The
module also proves that the support of the associated elementary function is
open.

## The levels

Write \(g_w\) for the matrix of a similitude \(g\) in the coefficient factor
\(B_w\) (`component w`), where \(w\) runs over the finite index set
`C.unitary.W`. Each \(B_w\) is a nonarchimedean local field with valuation
\(v\).

- `principalLevel a` is the set of similitudes whose components all lie in
  the principal congruence subgroup \(1 + \varpi^a M_{r+1}(\mathcal O_w)\);
  `principalLevel 0` is the hyperspecial subgroup `C.K`
  (`K_subgroup_eq`).
- `regularLevel` is the set of integral similitudes whose reduction is
  diagonal in every coefficient factor. In each factor it is the
  `leviCongruenceSubgroup` of the singleton block shape: the integral
  invertible matrices whose off-diagonal entries lie in the maximal ideal.
  It contains `principalLevel 1` and lies in `principalLevel 0`.
- `regularFiltration` is `regularLevel` at index 0 and
  `principalLevel (j + 1)` at index \(j + 1\). Every member is open and
  compact (`isOpen_regularFiltration`, `isCompact_regularFiltration`), the
  family decreases, `regularLevel` normalizes each member
  (`regularLevel_le_normalizer`), and the positive members intersect in the
  identity (`eq_one_of_forall_mem_principalLevel`).

Each member has an Iwahori factorization with respect to the lower
unitriangular group `C.oppositeRadical`, the diagonal torus `C.T` and the
upper unitriangular group `C.N`
(`exists_factor_of_mem_regularFiltration`). The factorization comes from
the Iwahori factorization of each matrix component. The components are then
glued back into a similitude (`exists_similitude_factor`,
`exists_similitude_factor_of_components`): if each component of \(g\) is
\(l_w d_w u_w\), then uniqueness of the lower–diagonal–upper factorization
(`singletons_factor_unique`), applied to \(g\) and to the image of \(g\)
under the adjoint involution, shows that the glued factors are themselves
similitudes.

## Embedded subgroups

The results are stated for a group `G'` with a closed embedding
`ι : G' →* C.G`. This covers the full group (`ι` the identity) and standard
Levi subgroups (`ι` the inclusion). Three conditions describe `ι` and the
element `t`:

- `IsEntrySupported ι E`: there is a set `E` of allowed positions
  \((w, i, j)\), and every off-diagonal entry of every \(\iota(y)_w\) outside
  `E` vanishes. The main theorem also assumes `E` symmetric.
- `IsFactorClosed ι`: if \(\iota(y) = l\,d\,u\) with \(l\) lower
  unitriangular, \(d\) diagonal and \(u\) upper unitriangular, then
  \(l\), \(d\) and \(u\) lie in the image of `ι`.
- `IsRegularFor E t`, for a diagonal similitude \(t\): for every allowed
  position \((w, i, j)\) with \(i < j\),
  \(v(t_{w,ii}) < v(t_{w,jj})\).

Conjugation by a regular \(t\) maps the upper unitriangular part of a member
of the filtration into the next principal level, and conjugation by
\(t^{-1}\) does the same for the lower part
(`conj_mem_principalLevel_succ_of_mem_N`,
`inv_conj_mem_principalLevel_succ_of_mem_oppositeRadical`). The pulled-back
filtration is cofinal among the identity neighbourhoods of `G'`
(`exists_regularFiltration_comap_subset`). That proof applies
`exists_subset_nhds_of_isCompact` to the decreasing compact sets, whose
intersection is the identity. These facts make the pulled-back filtration a
`Jacquet.StrictIwahoriFiltration` (`strictIwahoriFiltration`).

## Main results

`regularCompactOpenLevel hι` is the compact open level of `G'` with
underlying subgroup `C.regularLevel.comap ι`.

`isElementaryTraceLevel` assumes:

- `G'` is a Hausdorff topological group and `ι` is a closed embedding;
- `IsEntrySupported ι E` holds with `E` symmetric, and `IsFactorClosed ι`
  holds;
- `K` is a compact open level of `G'` with underlying subgroup
  `C.K.subgroup.comap ι`;
- `ι t ∈ C.T` and `IsRegularFor E (ι t)` hold.

Under these assumptions it proves
`Jacquet.IsElementaryTraceLevel K (C.regularCompactOpenLevel hι)
(C.N.comap ι) (C.T.comap ι) (C.oppositeRadical.comap ι) t 1`. The proof
establishes the fields of that structure in turn:

- `le` and `levi_eq`: the regular level lies in `C.K`, and an integral
  diagonal similitude lies in the regular level
  (`mem_regularLevel_of_isDiag`).
- `contraction`: the Iwahori factorization comes from
  `exists_factor_of_mem_regularFiltration` and `IsFactorClosed`.
  Conjugation by \(t\) preserves the upper and lower parts. The torus
  commutes with itself. Large powers of \(t\) conjugate every upper
  unitriangular element into the level (`exists_pow_conj_mem_principalLevel_one`).
  The powers \(t^{-s} (J \cap \bar N) t^{s}\) shrink to the identity, again
  by `exists_subset_nhds_of_isCompact`.
- `doubleCoset`: this follows from the strict Iwahori filtration through
  `Jacquet.doubleCoset_eq_twistedLeviSaturation`.
- `transporter`: suppose \(k\) is in `C.K` and \(m\,t\,k = k\,m'\,t\) with
  \(m\) and \(m'\) integral diagonal. Then \(k_{w,ij} = 0\) unless
  \(v(t_{w,ii}) = v(t_{w,jj})\) (`apply_eq_zero_of_diag_transporter`).
  Regularity makes these valuations distinct whenever the position is
  allowed, so \(k\) is diagonal and lies in the regular level.

`isElementaryTraceLevel_self` is the case of the full group. It takes `ι` to
be the identity and `E` to be all positions, so the conditions say that
\(v(t_{w,ii})\) strictly increases in \(i\) in every coefficient factor. The
result is `Jacquet.IsElementaryTraceLevel C.K (C.regularCompactOpenLevel _)
C.N C.T C.oppositeRadical t 1`.

## Openness of the elementary support

`Jacquet.IsElementaryTraceLevel.isOpen_elementarySupport` holds for any
topological group and any automorphism `σ`. From
`IsElementaryTraceLevel K J N M Nbar t σ` it proves that
`BaseChange.elementarySupport K M t σ` is open. The support is the union,
over \(k \in K\), of the translates \(k^{-1}\,(J t J)\,\sigma(k)\). It
contains each translate because \(K\) contains \(J\) and
\(K \cap M = J \cap M\); conversely, the term with \(k\) and \(j = 1\) gives
each point of the support. The double coset \(J t J\) equals the
\(J\)-saturation by the `doubleCoset` field, and it is open because \(J\) is
open.

## Provenance

The construction is the standard one behind the Iwahori factorization of
congruence subgroups of \(\mathrm{GL}_n\) over a nonarchimedean local field,
applied to the diagonal congruence subgroup and to each coefficient factor
of the unitary similitude group. Labesse, *Fonctions élémentaires et lemme
fondamental pour le changement de base stable*, Duke Math. J. 61 (1990),
proves Proposition 7 (p. 524–525) from his Proposition 4 and Casselman's
theorem on traces of elementary functions and Jacquet modules. The
Library's formulation of that step, `Jacquet.IsElementaryTraceLevel`, asks
for a factorized level, and this module constructs one. The definitions `IsEntrySupported`,
`IsFactorClosed` and `IsRegularFor` are internal formulations that make the
argument apply to the full group and to standard Levi subgroups alike.

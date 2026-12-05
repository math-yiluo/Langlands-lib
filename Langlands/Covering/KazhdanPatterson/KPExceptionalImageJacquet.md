# The exceptional image: Jacquet module, socle and head

This module proves Kazhdan–Patterson, Theorem I.2.9(a), (b) and (e), for
the genuine principal series \(V(P)\) of a Kazhdan–Patterson cover of
\(\mathrm{GL}_{s+1}(F)\) at an exceptional character \(P\). Let
\(I_0:V(P)\to V(P^{w_0})\) be an absolutely convergent standard integral
along a lift \(g_0\) of the longest permutation \(w_0\) (`Fin.revPerm`), for
a Haar measure, and let \(E=\operatorname{Im}I_0\)
(`kpPrincipalSeriesIntertwinerImage`). Then:

- (e) the normalized Borel Jacquet module of \(E\) is isomorphic to the
  torus representation of \(P^{w_0}\)
  (`nonempty_jacquet_kpPrincipalSeriesIntertwinerImage`);
- \(E\) is irreducible (`isIrreducible_kpPrincipalSeriesIntertwinerImage`);
- (a) \(E\) is the irreducible socle of \(V(P^{w_0})\): every injective
  intertwiner from an irreducible representation into \(V(P^{w_0})\) has
  image \(E\) (`isIrreducibleSocle_kpPrincipalSeriesIntertwinerImage`);
- (b) \(E\) is the irreducible head of \(V(P)\): every surjective
  intertwiner from \(V(P)\) onto an irreducible representation has kernel
  \(\ker I_0\) (`isIrreducibleHead_kpPrincipalSeriesIntertwinerImage`).

`kpExceptionalImageAtCover_of` assembles these into
`KPExceptionalImageAtCover` at a fixed cover, and `kpExceptionalImage_of`
derives `KPExceptionalImageStatement` from three Library statements, taken
as hypotheses:

- `KPPrincipalBorelAdjunctionStatement` (Kazhdan–Patterson, Lemma I.2.7):
  an admissible representation has a nonzero map to \(V(R)\) exactly when
  its normalized Borel Jacquet module contains the torus representation of
  \(R\);
- `KPIntertwiningRationalityStatement`: the standard integrals continue to
  Laurent families with cleared poles;
- `KPNormalizedWeylIntertwiningStatement`: the composition law of the
  pole-cleared operators, Kazhdan–Patterson Theorem I.2.6.

The last two enter only through the kernel comparison
`HasKPIntertwiningIntegral.not_ker_le_of_ne_revPerm` of
`KPExceptionalImageKernels`. This file does not prove the three statements.

## Inputs from the Library

- `kpPrincipalBorelJacquet` (Kazhdan–Patterson, Proposition I.2.1, p. 61,
  in normalized form): at a regular character, with lifts \(g'_w\) of all
  permutations, the normalized Borel Jacquet module of \(V(P)\) is the direct
  sum of the torus representations \(\tau_w\) of \(P^{g'_w}\).
- `kpPrincipalSeriesQuotientJacquet`: a nonzero quotient of \(V(P)\) has
  nonzero Jacquet module. For this step Kazhdan–Patterson cite
  Bernstein–Zelevinsky, §2.4, in the proofs of Corollary I.2.8 (p. 71) and of
  Theorem I.2.9 (p. 72).
- `kpPrincipalSeriesHom` (Proposition I.2.2): at a regular character,
  homomorphisms between principal series induced from one maximal commutative
  subgroup form a space of dimension at most one.
- `nonempty_principalSeries_iso`, `nonempty_torusRepresentation_iso`
  (Stone–von Neumann), from `KPPrincipalSeriesCentralCharacterIso`.
- `isAdmissible_torusRepresentation`, `isAdmissible_principalSeries`, from
  `KPPrincipalSeriesInterpolation`: the torus representation and \(V(P)\)
  are admissible.
- `isKPRegular_of_isKPExceptionalCharacter`,
  `isKPRegular_kpWeylTwist_of_isKPExceptionalCharacter` and
  `norm_kpRootPowerCharacter_lt_one_of_isKPExceptionalCharacter` from
  `KPExceptionalRootData`: an exceptional character and its \(w_0\)-twist are
  regular, and an exceptional character lies in the convergence chamber of
  every permutation, so `kpIntertwiningConvergenceAtCover` gives convergent
  standard integrals along every lift for every Haar measure.
- `HasKPIntertwiningIntegral.ne_zero` from `KPIntertwinerNonvanishing`, and
  the kernel comparisons of `KPExceptionalImageKernels`: for a convergent
  integral \(I_w\) along a lift of \(w\),
  \(\ker I_w\subseteq\ker I_0\), and \(\ker I_0\not\subseteq\ker I_w\) when
  \(w\ne w_0\).

## General lemmas

- `trivialRadical_map_surjective`, `trivialRadical_map_injective`,
  `trivialRadical_map_range_eq_ker`: normalized radical coinvariants
  preserve surjections, injections (when the radical is a limit of compact
  subgroups) and exactness in the middle; these specialize the exactness
  results of `Jacquet.Localization`. `kpJacquet_map_surjective`,
  `kpJacquet_map_injective`, `kpJacquet_map_range_eq_ker` and
  `kpJacquet_map_comp_apply` state them for the Borel Jacquet functor
  `kpNormalizedJacquet` on genuine representations.
- Direct sums of smooth representations:
  `eq_directSumι_of_central` (a vector on which the centre acts by the
  character of one summand lies in that summand, when the summands have
  pairwise distinct central characters), `exists_directSumι_comp_ne_zero`
  (a nonzero map out of a direct sum is nonzero on some summand),
  `nonempty_iso_of_directSumι_comp_eq_zero` (a surjection onto a nonzero
  representation that vanishes on all summands but one irreducible summand
  restricts to an isomorphism on it) and `exists_apply_eq_of_central` (in a
  direct sum with distinct central characters, the image of a nonzero map
  from a representation with the central character of an irreducible
  summand contains the image of any other map from such a representation).
- Small facts: `smoothRep_eq_zero_iff`, `apply_eq_smul_of_iso`,
  `isIrreducible_of_iso`, `nontrivial_of_isIrreducible`,
  `range_le_of_apply_mem` (an intertwiner out of an irreducible
  representation that sends a vector to a nonzero vector of an invariant
  subspace has its range in that subspace), `ne_zero_of_injective`,
  `exists_mem_ne_zero_of_ne_bot`.
- Genuine subrepresentations and quotients: `kpGenuineSub`, `kpGenuineSubι`,
  `kpGenuineQuot`, `kpGenuineMkQ` with their range, kernel and exactness
  lemmas; admissibility passes to them
  (`kpGenuine_isAdmissible_of_injective`,
  `kpGenuine_isAdmissible_of_surjective`). `kpImageCorestriction` is
  \(I\) viewed as a surjection onto its image, with kernel \(\ker I\).

## Principal series facts

In namespace `KPPrincipalSeriesCharacter`:

- `isIrreducible_torusRepresentation`, `torusRepresentation_apply_center`:
  the torus representation is irreducible (Stone–von Neumann,
  `isIrreducible_smoothInduced_lagrangian`), and the centre of the covered
  torus acts on it by the central character.
- `rank_hom_principalSeries_le_one` (Proposition I.2.2): at a regular
  \(P\), the homomorphisms from \(V(P)\) to \(V(R)\), where \(R\) is
  induced from the same maximal commutative subgroup, form a space of
  dimension at most one. It is the first part of `kpPrincipalSeriesHom`.
- `nontrivial_jacquet_of_surjective`: a nonzero quotient of \(V(P)\) has a
  nonzero Jacquet module; this is `kpPrincipalSeriesQuotientJacquet`.
- `ker_eq_of_ne_zero`: at a regular \(P\), all nonzero intertwiners
  \(V(P)\to V(R)\) have the same kernel. The target is replaced by an
  isomorphic principal series induced from the subgroup of \(P\), by
  extending the central character of \(R\)
  (`exists_extension_isOpen_ker`); there the space of intertwiners has
  dimension at most one.
- `ker_le_of_isSubrepresentation_jacquet`: let \(P\) be regular, \(q\) a
  surjection of \(V(P)\) onto an admissible \(Y\) whose Jacquet module
  contains the torus representation of \(R\), and \(I:V(P)\to V(R)\)
  nonzero. Then \(\ker q\subseteq\ker I\). Lemma I.2.7 gives a nonzero
  \(a:Y\to V(R)\); then \(a\circ q\ne0\) has the kernel of \(I\) by
  `ker_eq_of_ne_zero`.
- `ker_le_of_directSumι_comp_ne_zero`: with \(\varphi\) the decomposition
  of `kpPrincipalBorelJacquet`, if the summand \(\tau_w\) maps nonzero to
  the Jacquet module of a quotient \(Y\), then it embeds (\(\tau_w\) is
  irreducible), and the previous lemma gives \(\ker q\subseteq\ker I\) for
  every nonzero \(I:V(P)\to V(P^{g'_w})\).

## Proof of (e)

Let \(p:V(P)\to E\) be the corestriction of \(I_0\), and
\(\Psi=\mathcal J(p)\circ\varphi^{-1}\) from \(\bigoplus_w\tau_w\) onto the
Jacquet module of \(E\), surjective by exactness. Since \(I_0\ne0\), \(E\ne0\),
so its Jacquet module is nonzero. If \(\Psi\) were nonzero on \(\tau_w\)
with \(w\ne w_0\), then for a convergent integral \(I_w\) along \(g'_w\)
(nonzero), `ker_le_of_directSumι_comp_ne_zero` would give
\(\ker I_0=\ker p\subseteq\ker I_w\), contradicting
`not_ker_le_of_ne_revPerm`. So \(\Psi\) restricts to an isomorphism from
\(\tau_{w_0}\) (`nonempty_iso_of_directSumι_comp_eq_zero`), and \(\tau_{w_0}\)
is isomorphic to the torus representation of \(P^{w_0}\) for the given lift
\(g_0\), since both twists have the same central character (`kpWeylTwist_eq`).

## Irreducibility

Let \(S\ne0\) be an invariant subspace of \(E\). It is admissible and maps
injectively to \(V(P^{w_0})\), so by Lemma I.2.7 its Jacquet module contains
the torus representation of \(P^{w_0}\) and is nonzero. The Jacquet module of
the inclusion \(S\to E\) is injective and nonzero; by (e) the Jacquet module
of \(E\) is irreducible, so it is also surjective. By exactness the Jacquet
module of \(E/S\) is zero. But \(E/S\) is a quotient of \(V(P)\), so it is zero
by `nontrivial_jacquet_of_surjective`, and \(S=E\). The step from (e) to
irreducibility thus uses Lemma I.2.7 and the quotient detection theorem
`kpPrincipalSeriesQuotientJacquet`, the step for which the source cites
Bernstein–Zelevinsky, §2.4.

## Proof of (a)

Let \(j':W'\to V(P^{w_0})\) be injective with \(W'\) irreducible. If some
\(j'(x)\ne0\) lies in \(E\), then `range_le_of_apply_mem`, applied to \(j'\)
and to the inclusion of the irreducible \(E\), gives
\(\operatorname{Im}j'=E\). Otherwise \(W_0=\operatorname{Im}j'\) meets \(E\)
in zero, so \(W_0\to V(P^{w_0})/E\) is injective. By Lemma I.2.7 there is a
nonzero \(t\) in the torus representation of \(Q=P^{w_0}\) mapping
injectively into the Jacquet module of \(W_0\). The Jacquet module of
\(V(Q)\) is the direct sum of the torus representations of the twists
\(Q^{g'_w}\); \(Q\) is regular, their central characters are pairwise distinct
(`eq_of_kpWeylTwist_eq_kpWeylTwist`), and the one for \(w=1\) is that of
\(Q\) (`kpWeylTwist_one`). Both the Jacquet module of \(E\) (by (e)) and the
torus representation of \(Q\) carry the central character of \(Q\), so by
`exists_apply_eq_of_central` the image of \(t\) in the Jacquet module of
\(V(Q)\) comes from the Jacquet module of \(E\). By exactness it maps to zero
in the Jacquet module of \(V(Q)/E\); but the Jacquet module of the injective
map \(W_0\to V(Q)/E\) is injective, so \(t=0\), a contradiction.

## Proof of (b)

Let \(q':V(P)\to W'\) be surjective with \(W'\) irreducible, \(K=\ker q'\)
and \(Y=V(P)/K\), an admissible nonzero quotient. Its Jacquet module is
nonzero, so the map from \(\bigoplus_w\tau_w\) onto it is nonzero on some
summand \(\tau_w\) (`exists_directSumι_comp_ne_zero`). For a convergent
integral \(I_w\) along \(g'_w\), `ker_le_of_directSumι_comp_ne_zero` and
`ker_le_ker_revPerm` give \(K\subseteq\ker I_w\subseteq\ker I_0\).
Conversely, \(q'(\ker I_0)\) is an invariant subspace of \(W'\). If it were
all of \(W'\), then \(V(P)=\ker I_0+K=\ker I_0\) and \(I_0=0\), which is
false (`HasKPIntertwiningIntegral.ne_zero`); so it is zero and
\(\ker I_0\subseteq K\).

## Assembly

`kpExceptionalImageAtCover_of` chooses a uniformizing element
(`GeneralLinear.Iwasawa.exists_isUniformizingElement`), gets existence of
the convergent longest integral for the given Haar measure from
`kpIntertwiningConvergenceAtCover`, and applies (a), (b) and (e).
`kpExceptionalImage_of` writes the rank \(r>0\) as \(s+1\) and specializes
the global rationality and Weyl statements to the cover.

## Source

Kazhdan–Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), §I.2,
Theorem I.2.9 and its proof, pp. 72–73 (PDF pp. 39–40). The proof of (e)
and (b) follows the source: a summand \(M(w)\), \(w\ne w_0\), of the Jacquet
module of the image would give, by Lemma I.2.7 and Proposition I.2.2, a
factorization contradicting Theorem I.2.6, and an irreducible quotient is
realized inside some \(V(P^w)\), where the quotient map is a multiple of
\(I_w\), and \(I_{w_0}\) factors through \(I_w\). Here the contradiction is
phrased as the kernel comparisons of `KPExceptionalImageKernels`, and the
socle statement (a) uses the distinct central characters of the summands of
the Jacquet module of \(V(P^{w_0})\).
[DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)

I. N. Bernstein and A. V. Zelevinsky, *Induced representations of reductive
\(p\)-adic groups. I*, Ann. Sci. École Norm. Sup. (4) 10 (1977), §2.4,
pp. 446–447: the source of the quotient detection step, which the Library
proves for these covers as `kpPrincipalSeriesQuotientJacquet`.

# The open-cell unit for the opposite of a standard parabolic

Let \(G\) be a connected reductive group over a nonarchimedean local field \(k\) with a
maximal split torus \(T\) and a generic cocharacter \(\nu\). Its rational points carry the
point topology. For a set \(K\) of simple roots let \(P_K=M_KU_K\) be the standard
parabolic, and for a standard cocharacter \(\zeta\) of \(K\) let
\(\bar P=M_K\bar U\) be the opposite parabolic (`oppositeParabolic i ζ`, with unipotent
radical `oppositeUnipotent i ζ`). The binders, instances and universes are those of
`RationalAubertFunctorJacquetStatement` (module
`Langlands.Representation.Aubert.General.RationalAubertOppositeInduction`).

This module applies the general open-cell unit of
`Langlands.Representation.Aubert.General.OppositeCellUnit` to the pair \((\bar P, U_K)\),
with \(\bar P=M_K\bar U\) as the semidirect decomposition and \(U_K\) as the subgroup
meeting \(\bar P\) trivially.

## The hypotheses

`rationalOppositeCell_hypotheses` proves, for every \(K\), \(\zeta\), the five hypotheses of
the general construction:

1. The Levi projection \(\bar P\to M_K\) is continuous. \(\bar P\) is the dynamic
   parabolic of the inverse \(\chi\) of \(\zeta\), and \(M_K\) is the centralizer of
   \(\chi\). The dynamic projection is continuous (`continuous_dynamic_projection`), and
   continuity transfers across the equal Levi factors
   (`IsSemidirectDecomposition.continuous_projection_of_levi_eq`).
2. \(\bar P\cap U_K=\{1\}\). \(U_K\) is the dynamic unipotent subgroup of \(\zeta\), the
   cocharacter opposite to \(\chi\), and it meets the parabolic of \(\chi\) trivially
   (`Dynamic.eq_one_of_mem_opposite_unipotent_of_mem_parabolic`).
3. The compact open subgroups \(L=(L\cap\bar P)(L\cap U_K)\) are cofinal. This uses the
   Iwahori factorization basis `rationalOppositeIwahoriBasisStatement`: its subgroups
   factor as \((L\cap\bar U)(L\cap M_K)(L\cap U_K)\), and the first two factors lie in
   \(\bar P\).
4. The opposite modulus balance
   \(\delta_{U_K}^{-1/2}\,\delta_{\bar U}^{1/2}\,\delta_{U_K}=1\) holds on \(M_K\). By Haar
   reciprocity (`rationalOppositeHaarReciprocity`), \(\delta_{\bar U}=\delta_{U_K}^{-1}\) on
   \(M_K\). So the middle factor equals the first, and the product is
   \(\delta_{U_K}^{-1}\delta_{U_K}=1\) by `Jacquet.inverseHalfCharacter_sq`.
5. \(\bar P\backslash G\) is compact: the quotient by a dynamic parabolic is compact
   (`BruhatTits.dynamicParabolicQuotientCompact`).

## The unit and its range

`rationalOppositeCellUnit hG i ν hi hν K ζ hζ` is the natural transformation
\[
  \mathrm{id}\longrightarrow r_{P_K}\circ i_{\bar P}
\]
on smooth representations of \(M_K\) on `Type (max (u+1) v)`. Here \(i_{\bar P}\) is
`canonicalOppositeInductionFunctor` and \(r_{P_K}\) is the normalized Jacquet functor
`jacquetFunctor` of the standard decomposition. It is the general `oppositeCellUnit`, for
the Haar measure `Measure.haar` on \(U_K\) with its Borel structure.

`rationalOppositeCellUnit_range`: the \(U_K\)-Jacquet class of every
\(f\in i_{\bar P}\sigma\) supported in the open cell \(\bar P U_K\) is the image under the
unit of a vector of \(\sigma\). This is `oppositeCellUnit_range`, with the compactness of
\(\bar P\backslash G\) from item 5.

The unit is by definition an instance of `oppositeCellUnit`, so the general formula
`oppositeCellUnit_app_apply` describes it. For every factored compact open \(L\), it sends
a vector \(t\) fixed by \(\bar P\cap L\) to \(\mu(L\cap U_K)^{-1}\) times the class of the
section supported on \(\bar P L\) with value \(t\) at the identity, where \(\mu\) is the
Haar measure on \(U_K\).

## Context

The map \(\sigma\to r_{P_K}(i_{\bar P}\sigma)\) is the contribution of the open double coset
\(\bar P P_K\) in the geometric lemma of Bernstein and Zelevinsky (*Induced representations
of reductive p-adic groups. I*, Ann. Sci. ÉNS 10 (1977)). The same normalized open-cell
sections occur in Renard's proof of the second adjunction,
`renard-2026-representations-groupes-reductifs-padiques`, VI.9.6, printed pp. 201–205.

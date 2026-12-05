# Endomorphisms of genuine principal series under the root condition

The theorem `Langlands.KazhdanPatterson.kpPrincipalSeriesEndomorphism` proves
`KPPrincipalSeriesEndomorphismStatement.{u}`, stated in
`Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesIrreducibilityInputStatements`.

## Statement

Let \(F\) be a nonarchimedean local field containing a primitive \(n\)-th root of
unity, with \(n\ne0\) in \(F\). Let \(H\) be the Hilbert pairing or its inverse,
and let \(\sigma\) be the parameter-\(c\) Kazhdan–Patterson cocycle
`steinbergKPCocycle` on \(\mathrm{GL}_r(F)\), \(r>0\), with its normalized
diagonal formula. Fix an open local splitting \(D\), a faithful character
\(\varepsilon\) of \(\mu_n(F)\), and a maximal abelian subgroup \(\Omega\) of the
covered diagonal torus. Let \(\omega'\) be a continuous genuine character of
\(\Omega\), and \(\omega\) its restriction to the centre of the covered torus.
Assume that for every \(i<j\) the root character
`kpRootPowerCharacter σ H c n hA hσ ω i j` differs from the normalized absolute
value `kpAbsoluteValueCharacter F` and from its inverse. Then the space of
endomorphisms of the genuine principal series `kpGenuinePrincipalSeries` induced
from \(\omega'\) has rank one over \(\mathbb C\).

## Proof

The proof applies `kpPrincipalSeriesEndomorphism_of_weylTranslate`
(module `Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesEndomorphismReduction`).
It is given the theorem `kpPrincipalSeriesWeylTranslate`
(module `Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesWeylTranslate`), which proves
`KPPrincipalSeriesWeylTranslateStatement.{u}`.

That reduction runs as follows; see [the reduction](KPPrincipalSeriesEndomorphismReduction.md).

1. A Weyl translate of \(\omega\) has interval-valued coordinate characters
   (`KPStandardPosition`).
2. The Weyl-translate isomorphism replaces \(\omega'\) by a continuous genuine
   extension of that translate.
3. The Stone–von Neumann theorem for the covered torus gives an irreducible
   finite-dimensional genuine representation \(\tau\) of the covered torus whose
   endomorphism space has rank one.
4. The commuting algebra of the induction of \(\tau\) is then bounded in two steps:
   - the Levi reduction `kpLeviReduction_rank_le_one` reduces it to the standard Levi
     \(L\) of the stabilizer;
   - the block-case bound `kpBlockCase_rank_le_one` bounds it there by the
     Bernstein–Zelevinsky support filtration.

## Provenance

The statement is the endomorphism input of the Library's reduction
`kpPrincipalSeriesIrreducibility_of_inputs` for genuine principal series under the
root condition. That reduction follows Kazhdan and Patterson, *Metaplectic forms*,
Publ. Math. IHÉS 59 (1984), Corollary I.2.8, printed p. 71
([DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)). The Lean proof does not
follow that paper's route. It computes the commuting algebra by the support filtration
described in the reduction's Markdown.

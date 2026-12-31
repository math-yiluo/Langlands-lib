# Bruhat decomposition for pointwise alcove fixers

`Facet.iwahoriBruhat` proves `Facet.IwahoriBruhatStatement` from
`FacetHeckeFormula`. Work over one nonarchimedean local field \(F\), with
the finite field \(k\), field frame, tame frame and tame grading of that
statement. Assume `WaldspurgerGood N (ringChar k)` and
\(\operatorname{rank}_{\mathbb Z}D.X\le N\). Fix an invariant identification
`e` with the real cocharacter space, a position \(v_0\) of the transport
\(t\), and inherited data `Y : Inherited t S W v₀ e P`. Write \(C=Y.C\)
and \(G=C.G\).

For a regular \(c\), let \(I_c\) be `C.alcoveFixer t c`, the intersection
of the full point fixers over all positions in the alcove of \(c\).
`Inherited.twoAlcoveBruhat` allows two regular positions \(c_1,c_2\).
For each \(g\in G(F)\) there is a unique \(n\) in `t.iwahoriWeyl v₀` for
which
\[
  g=a h b,\qquad a\in I_{c_1},\quad b\in I_{c_2},
  \qquad C.\mathrm{Lifts}\ t\ n\ h .
\]
Here \(h\) carries every position \(u\) to \(n(u)\). Uniqueness concerns
the motion \(n\). The theorem permits choices of \(a,h,b\).

## Covering for point fixers

`Chart.Realizes.normalizer_cover_fixer` first treats arbitrary positions
\(v_1,v_2\) and their individual full fixers. It uses realization of \(t\),
normalization by \(W\) and `C.MaxApartment`, besides the characteristic
and rank bounds. In the inherited case `Y.realizes`, `Y.words` and
`Y.base.special.maxApartment` supply these hypotheses.

Fix one maximal split torus \(a:T\to G\) provided by `C.MaxApartment`.
Use the building from `bruhatTitsCompletionCertificate`, with apartment
torus \(j:S'\to G\). Apply `exists_aligned_fixer_of_splitLattices` at
each \(v_i\) with this same \(a\). The inputs are `kpLieGaloisTransport`
and the split lattice equality obtained from `facetChevalleyDescent`
and `kpSplitChevalleyLattices`. The two applications give apartment
points \(x_i\), elements \(d_i\in G(F)\) and isomorphisms
\(b_i:T\to S'\) satisfying
\[
  \operatorname{Int}(d_i)\circ j\circ b_i=a .
\]
By `Chart.KPFixerAt`, the full fixer of \(v_i\) is the compact stabilizer
at the translate by \(d_i\) of the building point represented by \(x_i\).
Thus if \(p\) belongs to the sharp fixer of \(x_i\), then
\(d_i p d_i^{-1}\) fixes \(v_i\). `Chart.KPFixerAt.conj_mem_fixer`
uses inclusion of the sharp fixer in the compact stabilizer and
equivariance of the latter.

The common apartment property, in the factorization form of
`ApartmentQuotient.hasCommonTranslatedApartment_iff_factorization`, gives
\[
  d_1^{-1}g d_2=p n' q
\]
with \(p,q\) in the sharp fixers of \(x_1,x_2\), respectively, and
\(n'\) a normalizer point for \(j\). Hence
\[
  g=(d_1 p d_1^{-1})\, (d_1 n' d_2^{-1})\, (d_2 q d_2^{-1}).
\]
The two alignments can have different \(d_i\). Conjugating \(a(t)\) by
the middle factor first gives \(j(b_2(t))\) under \(d_2^{-1}\).
Conjugation by \(n'\) preserves \(j(S'(F))\), and conjugation by \(d_1\)
takes this image to \(a(T(F))\) using \(b_1^{-1}\). Interchanging the
alignments and using \((n')^{-1}\) proves the reverse inclusion. These
are the calculations in `aligned_conj_mem` and `aligned_normalizes`.

## Passing to alcoves and proving uniqueness

For each \(c_i\), `Chart.Realizes.exists_fixer_eq_alcoveFixer` from
`FacetAlcoveGeneric` selects a position \(v_i\) in its alcove with full
fixer exactly \(I_{c_i}\). Rewriting both subgroups by these equalities
gives the required normalizer covering. The second part of
`iwahoriWeylLift` supplies a motion lifted by the middle factor.

`Chart.bruhat_of_normalizer` from `FacetAlcoveBruhat` now applies.
Its disjointness argument compares any two lifts in one double coset.
The right fixer fixes every position in the source alcove. Rigidity for
the left fixer, applied to the difference of the two rational
displacements, forces the lifts to have the same target there.
Affineness along short segments starting at \(c_2\) extends agreement
to every position. Both permutations fix all other points.

Finally `iwahoriBruhat` takes \(c_1=c_2=c_0\). The stated condition
`t.InClosure v₀ c₀` is allowed but unnecessary for the two-alcove argument.

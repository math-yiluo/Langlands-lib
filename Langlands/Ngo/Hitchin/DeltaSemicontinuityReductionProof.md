# Proof that 5.6.2 and 5.6.5 follow from Lemmas 5.6.1 and 5.6.3

The theorem `Langlands.Ngo.Hitchin.deltaAntitoneOnStrataReduction` proves
`DeltaAntitoneOnStrataReduction`: Ngô's 5.6.2 and 5.6.5
(`DeltaAntitoneOnStrataStatement`) follow from the semicontinuity of the
Chevalley ranks (`ChevalleyRankSemicontinuityStatement`, Ngô's Lemme 5.6.3)
and the constancy of \(\delta\) on the strata
(`DeltaConstantOnStrataStatement`, Ngô's Lemme 5.6.1). Source: B. C. Ngô,
*Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111 (2010),
printed pp. 100–101, `ngo-2010-fundamental-lemma-published`.

The proof uses three lemmas in the namespace
`Langlands.Ngo.Hitchin.DeltaSemicontinuityReductionProof`, two of which are
purely topological, and the theorem `Langlands.Ngo.deltaAtPoint_closedPoint`
of `Langlands.Ngo.DeltaStrataProof`.

## Closedness of the upper level sets

`isClosed_le_of_rank_add` works over any scheme \(S\). Let \(E\) be a
commutative group scheme over \(S\) with smooth structure morphism, \(n\) a
natural number and \(\delta:S\to\mathbb N\) a function such that
\(r+\delta(s(\mathrm{pt}))=n\) whenever a geometric point
\(s:\operatorname{Spec}\Omega\to S\) has fibre of ranks \((r,t)\) in the sense
of `HasChevalleyRanks` (\(\mathrm{pt}\) is the closed point of
\(\operatorname{Spec}\Omega\)). Assuming 5.6.3, for every \(m\) the set
\(\{y : m\le\delta(y)\}\) is closed: it is the complement of
`chevalleyRankLocus E (fun a _ => n + 1 - m ≤ a)`, which is open by the third
part of 5.6.3.

For the equality of sets (with truncated subtraction on \(\mathbb N\)):

- If \(y\) lies in the locus, there are a geometric point \(s\) with \(y\) in
  its range and ranks \((a,t)\) of its fibre with \(n+1-m\le a\). The
  spectrum of a field has a single point, so \(s(\mathrm{pt})=y\) and
  \(a+\delta(y)=n\); hence \(\delta(y)<m\).
- If \(\delta(y)<m\), take the geometric point
  `componentCountGeometricPoint y` over the algebraic closure of the residue
  field of \(y\); it maps the closed point to \(y\)
  (`componentCountGeometricPoint_closedPoint`). The first part of 5.6.3 gives
  ranks \((a,t)\) of its fibre, so \(a+\delta(y)=n\), whence
  \(n+1-m\le a\) and \(y\) lies in the locus.

## Locally closed level sets

`isLocallyClosed_eq_of_isClosed_le`: if every \(\{m\le\delta\}\) is closed,
then \(\{\delta=m\}=\{m\le\delta\}\cap\{m+1\le\delta\}^c\) is the
intersection of a closed and an open set, hence locally closed.

## Decrease along the strata

`antitone_of_isClosed_le`: let \(S\) be a `FrontierStratification` of a
topological space, \(\delta\) a function to \(\mathbb N\) with closed upper
level sets, and \(\delta_S\) a function on the strata with
\(\delta=\delta_S\circ\text{label}\). If \(i\le j\), pick a point \(y\) of the
stratum \(i\) (strata are irreducible, hence nonempty). By the frontier
condition \(y\) lies in the closure of the stratum \(j\). That stratum lies in
the closed set \(\{\delta_S(j)\le\delta\}\), so its closure does too, and
\(\delta_S(j)\le\delta(y)=\delta_S(i)\). So \(\delta_S\) is antitone.

## The theorem

Fix the data of `DeltaAntitoneOnStrataStatement`, with
\(U\) = `regularBase X rs a`, \(\Delta\) = `cameralDelta X rs a ρ π hπ P F κ` and
\(\delta(y)\) = `deltaAtPoint U.left Δ (forgetToRegular X rs a π x y)`, and
apply 5.6.1 to the same data; it gives the extension invariance of \(\Delta\)
and the constancy of \(\delta\) on the strata.

- For a geometric point \(s\) of the pointed base,
  `deltaAtPoint_closedPoint` (which uses the extension invariance) applied to
  \(s\circ\texttt{forgetToRegular}\) gives
  \(\Delta_\Omega(s\circ\texttt{forgetToRegular})=\delta(s(\mathrm{pt}))\).
  So the hypothesis on \(E\) becomes \(r+\delta(s(\mathrm{pt}))=n\), and
  `isClosed_le_of_rank_add` gives the closedness of every
  \(\{m\le\delta\}\); `isLocallyClosed_eq_of_isClosed_le` gives conclusion 1.
- For a radicial stratification of the pointed normalization, 5.6.1 gives for
  every stratum \(i\) a value \(\delta_S(i)\) taken by \(\delta\) on the
  stratum (chosen with `choose`), so \(\delta=\delta_S\circ\text{label}\), and
  `antitone_of_isClosed_le` applied to the underlying frontier stratification
  shows that \(\delta_S\) is antitone. This is conclusion 2.

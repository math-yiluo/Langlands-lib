# Compact support of cuspidal coefficients on covered standard Levis

The theorem `Langlands.KazhdanPatterson.kpLeviHarishChandraForward` proves
`KPLeviHarishChandraForwardStatement.{u,v}`. For the covered standard Levi
\(\widetilde M_K\) of a central cover of \(\mathrm{GL}_r(F)\), put
\(\widetilde H_K=\texttt{kpLeviDeterminantUnit}\,\sigma\, K\). It is the
preimage of the product of the determinant-unit subgroups of the linear
blocks. The theorem says that if every proper standard normalized Jacquet
module of a smooth representation \(\tau\) of \(\widetilde M_K\) vanishes,
then every coefficient of \(\tau|_{\widetilde H_K}\) against a smooth
functional of its dual has compact support on \(\widetilde H_K\).

## Contraction and vanishing

Use the block shape `kpRootShape r K` of \(M_K\) and a uniformizer
\(\varpi\) of \(F\). A dominant block torus element is diagonal with entries
\(\varpi^{\lambda_j(b)}\) in block \(j\), with each \(\lambda_j\) antitone.
An adjacent pair \(a,a+1\) in block \(i\) gives a simple root
\(\beta\in K\) (`mem_of_val_eq_index`). Erasing \(\beta\) cuts this block
after the coordinate \(a\). The entry calculation
`leviEmbedding_entry_eq_of_mem_unipotent_erase` shows that an element of
\(U_{K\setminus\{\beta\}}\cap M_K\) differs from the identity only
in the upper right rectangle of that cut block. The same applies to its
inverse. Conjugation by the block torus scales each entry in the rectangle
by \(\varpi^{\lambda_i(b)-\lambda_i(b')}\). Antitonicity bounds each such
exponent below by \(\lambda_i(a)-\lambda_i(a+1)\).
The linear contraction theorem `torus_conj_eventually_mem` then gives
`exists_gap_conj_mem_of_mem_unipotent_erase`.

Fix a compact open subgroup \(H\) of \(\widetilde M_K\), an element \(c\)
and a vector \(w\). The vanishing Jacquet module for \(K\setminus\{\beta\}\)
puts \(w\) in the span of \(\tau(u)y-y\) for \(u\) in the lifted radical
inside \(\widetilde M_K\). A lift \(t\) of a block torus element lies over
the Levi for \(K\setminus\{\beta\}\), since its projection is diagonal.
The continuous canonical radical splitting is equivariant under
conjugation by \(t\) (`conjugate_radicalLift`). Thus the contraction bound
in the linear group makes \(c t u t^{-1} c^{-1}\) lie in \(H\).
Averaging over \(H\) identifies the translates \(\tau(c t u)y\) and
\(\tau(c t)y\). Span induction takes the maximum of the bounds when
adding two relations. This proves `exists_gap_average_eq_zero`, and
`exists_uniform_gap_bound` takes a common bound for finitely many
translations and vectors and all adjacent pairs.

## Compactness on the determinant-unit subgroup

Let \(\widetilde K_0\) be the preimage of the product of the integral
general linear groups in the blocks. Properness of the cover projection
gives compactness of \(\widetilde K_0\), and continuity gives openness
(`exists_integral_openSubgroup`). The blockwise Cartan theorem writes the
projection of \(g\in\widetilde H_K\) as an integral matrix tuple, a dominant
torus element and an integral matrix tuple. Lift the first and the torus
factors, and define the last lift by the required product equality for
\(g\). The first and last lifts belong to \(\widetilde K_0\).

The \(\widetilde K_0\)-orbit of \(w\) is finite by smoothness and compactness.
Compactness also gives a finite cover of \(\widetilde K_0\) by cosets \(Hc\).
In the average over \(H\), one can replace the first integral factor by its
coset representative \(c\) and absorb the last integral factor into \(w\),
obtaining a vector in its finite orbit. A nonzero averaged
orbit value therefore forces all adjacent gaps below the common bound.
The determinant-unit condition also forces \(\sum_b\lambda_i(b)=0\) in
each block. The finite bounded-gap result `finite_zeroSum_boundedGap`
then leaves finitely many torus tuples. Their chosen lifts give a finite
union of compact \(\widetilde K_0\)-double cosets. Its intersection with
the closed subgroup \(\widetilde H_K\) contains the support
(`hasCompactSupport_average_kpLeviDeterminantUnit`).

A smooth functional for the restriction is smooth for the full group
because \(\widetilde H_K\) is open. Intersecting identity neighbourhood
subgroups with \(\widetilde K_0\) gives a compact open subgroup basis.
`Compact.exists_dual_averageMap_eq` then lets the functional be evaluated
after averaging over some \(H\), so the coefficient inherits compact
support from the averaged orbit.

## Sources

The linear contraction and averaging argument is from Bernshtein and
Zelevinskii, *Representations of the group GL(n,F) where F is a
non-Archimedean local field* (1976), Theorem 3.21 and §§3.22–3.23,
especially the implication from Jacquet relations to vanishing in 3.22
(printed pp. 34–35, `bernstein-zelevinsky-1976-representations-gln`).
The proof uses the Library's linear gap and Cartan bounds in
`Langlands.Representation.CuspidalSupport.DeterminantUnitCartanSupport`
and `Langlands.AllField.Representation.CuspidalSupport.DeterminantUnitCartanSupport`.
Kaplan and Szpruch, *A note on the representation theory of central
extensions of reductive p-adic groups* (2023), §3, printed p. 4368,
state the characterization for finite central extensions and identify
equivariance of the radical splitting as an input
(`kaplan-szpruch-2023-central-extensions`).

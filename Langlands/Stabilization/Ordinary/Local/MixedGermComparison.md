# Comparing mixed forms on the original regular rows

This criterion concerns the passage to singular inputs in Arthur, *A stable
trace formula I. General expansions*, §6, pp. 86–87, Local Theorem 1′ and
Propositions 6.1–6.2. It applies the subtraction in *A stable trace formula
III*, §3, pp. 30–34, (3.3)–(3.4), to one place at a time. The local
models for passage to singular evaluations are Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, III.7.4,
pp. 401–405, and V.1.11, pp. 489–490, (1)–(4).

## The finite-place condition

Take a source Levi inclusion \(L:M\to X\) over a nonarchimedean local
field of characteristic zero and a germ centre \(a\) on \(M\). Write
\(D=\mathrm{sourceGeom}(M)\), \(e_i\) for the normalized orbital evaluation
in `M.tests`, and \(N_a\) for `regularNear` at the parameter of \(a\).
The pairs in `GermSliceGenerator` are functions on \(D\) and on the regular
indices of \(M\), respectively. There are two kinds.

* A Levi orbital test class \(q\) gives \((\delta\mapsto\delta(q),0)\).
* Take comparison inputs \(C\) for a triplet on \(X\), an ambient centre,
  and a paired expansion `PairedGermExpansion` with finitely many middle
  terms and top maps \(g^{\mathcal E},g\). Assume the local induction
  hypotheses for the comparison and germ pair assertions on the domains
  used for these middle terms. An ambient test class \(f\) gives
  \[
  \left(\delta\mapsto (I_M^{\mathcal E}-I_M)(\delta,f),\quad
         i\mapsto ((g^{\mathcal E}-g)e_i)(f)\right).
  \]
  The first component uses `weightedDefect C`, with the endoscopic
  integral evaluated using the stable data in \(C\).

`MixedWeightedGermSlice L a b` means that some pair \((b,r)\) is in the
complex span of these generators and \(r\) vanishes on a neighbourhood
in \(N_a\) restricted to the ambient regular indices. Thus the total
top contribution must cancel there. This includes the case of a common
top map in every paired expansion.

## The mixed criterion

Let \(W\) be a finite set of such finite places with data \(X_w,M_w,L_w\),
spaces \(D_w\), an available `LocalTriplet` on every \(X_w\), and sets
\(Z_w\) of centres satisfying `GermCentreCover`. At a finite set \(V\)
of real places use the induced Levi spaces and orbital data of
`MixedGermCentres`, with finite geometric outer order on the supported
ambient components and `kEquiCharts`. Let \(E_v\) denote `kEquiGeom`
tensored with the dual Haar line. Take two multilinear forms \(H,G\)
in the \(D_w\) and \(E_v\). For every tuple \(a\) of centres in the
\(Z_w\), assume the following.

* When each finite-place distribution belongs to the space over its
  centre, every one-variable real slice of each form satisfies `kEquiLocal`.
* At each `kMeasuredRegular` real tuple \(y\), each finite-place slice of
  \(H-G\) at \(w\) satisfies `MixedWeightedGermSlice` at \(a_w\) whenever at
  each other finite place the input belongs to the space over its centre
  or is an ambient regular orbital evaluation. The expansion data and
  neighbourhood can depend on all the fixed inputs.

Then `MixedGermComparisonStatement` asserts that \(H=G\) on the whole
product if and only if, for each such \(y,a\), on a neighbourhood in
\(\prod_w N_{a_w}\) one has
\[
  H((e_{i_w})_w,y)=G((e_{i_w})_w,y)
\]
whenever every \(i_w\) is ambient regular. Here the evaluations themselves
are used, before taking ordinary germ projections.

This implication uses local induction only through the stated middle-term
hypotheses. It makes no use of global stabilization or of the general
twisted local stabilization theorem. Identifying the compound forms,
verifying their slice conditions and supplying regular comparison remain
separate mathematical inputs.

# The contragredient formulas for a cuspidal segment

## Setting

Let \(F\) be a nonarchimedean local field and \(n\) a positive integer with
\(n\cdot 1_F\ne 0\). For every rank \(s\), the cover of \(\mathrm{GL}_s(F)\) is the
central extension by \(\mu_n(F)\) (`rootsOfUnity n F`) defined by the cocycle \(K_s\)
twisted by the determinant cocycle of \(H\) and \(c\), with local splitting data
\(D_s\). A faithful character \(\varepsilon\) of \(\mu_n(F)\) fixes the genuine
category, and the contragredient of an \(\varepsilon\)-genuine representation is
\(\varepsilon^{-1}\)-genuine.

Let \(\Delta=[a,b]_\rho\) be a cuspidal segment (`KPCuspidalSegment … ε`) of degree
\(r=\deg\Delta\), and \(\Delta^\vee=[-b,-a]_{\rho^\vee}\) its dual segment
(`KPCuspidalSegment.contragredient`, a cuspidal segment for \(\varepsilon^{-1}\)). For a
character \(\omega\) of the centre of the rank-\(r\) cover, \(\Pi(\Delta)_\omega\) and
\(\overleftarrow{\Pi}(\Delta)_\omega\) are the normalized inductions of metaplectic tensor
products, for \(\omega\), of the ascending family
\((\rho\nu_\rho^a,\dots,\rho\nu_\rho^b)\) and of the descending family
\((\rho\nu_\rho^b,\dots,\rho\nu_\rho^a)\).

## Results

`kpSegmentContragredientStatement` proves `KPSegmentContragredientStatement`: for the
Kazhdan–Patterson covers with Steinberg cocycles and the Hilbert pairing \(H\) or its
inverse, every cuspidal segment \(\Delta\) for \(\varepsilon\) and every central character
\(\omega\) satisfy `KPSegmentContragredientFormulas`: \(\Delta^\vee\) is a cuspidal segment
for \(\varepsilon^{-1}\),
\(\Pi(\Delta)_\omega^\vee\cong\overleftarrow{\Pi}(\Delta^\vee)_{\omega^{-1}}\), and the
contragredients of \(Z(\Delta)_\omega\) and \(L(\Delta)_\omega\) satisfy the defining
properties of \(Z(\Delta^\vee)_{\omega^{-1}}\) and \(L(\Delta^\vee)_{\omega^{-1}}\).

It is `kpSegmentContragredientStatement_of_socleHead` applied to `kpSegmentSocleHead`,
the Library proof of `KPSegmentSocleHeadStatement`. That statement is the first part of
Kaplan, Lapid and Zou, Proposition 7.2: for every segment and every pair of tensors as
above, some irreducible \(Z\) is the unique irreducible subrepresentation of
\(\Pi(\Delta)_\omega\) and the unique irreducible quotient of
\(\overleftarrow{\Pi}(\Delta)_\omega\), and some irreducible \(L\) is the unique
irreducible quotient of \(\Pi(\Delta)_\omega\) and the unique irreducible subrepresentation
of \(\overleftarrow{\Pi}(\Delta)_\omega\).

`kpSegmentContragredientStatement_of_socleHead` uses the first part only for the dual
segment \(\Delta^\vee\) and \(\varepsilon^{-1}\), and only its socle and cosocle
assertions, not its multiplicity-one clauses.

The intermediate results hold for arbitrary cocycles \(K_s\), \(H\), \(c\) and \(D_s\):

- `GenuineSmoothRep.isIrreducibleSocle_contragredient_of_swap`: let \(P\) be admissible
  with irreducible socle \(Z\), and \(P^\vee\cong P_v\). If some \(Y\) is the irreducible
  socle of \(P_a\) and the irreducible head of \(P_v\), then \(Z^\vee\) is the irreducible
  socle of \(P_a\). `GenuineSmoothRep.isIrreducibleHead_contragredient_of_swap` is the same
  statement with socle and head exchanged. These hold for genuine representations of any
  topological group in which compact open subgroups are cofinal.
- `KPCuspidalSegment.reverseClause`: for every tensor \(\tau\) of the ascending family of
  \(\Delta\) at \(\omega\), there is a tensor \(\tau_v\) of the descending family of
  \(\Delta^\vee\) at \(\omega^{-1}\) with \(\Pi(\Delta)_\omega^\vee\cong
  \overleftarrow{\Pi}(\Delta^\vee)_{\omega^{-1}}\), the two sides being the inductions of
  \(\tau\) and \(\tau_v\).
- `KPCuspidalSegment.socleClause` and `KPCuspidalSegment.headClause`: assume that for
  every pair of tensors of the ascending and descending families of \(\Delta^\vee\) the socle
  and cosocle assertions above hold. Then every \(Z\) with `IsKPSegmentSocle` for
  \(\Delta\) and \(\omega\) has `Z.contragredient` satisfying `IsKPSegmentSocle` for
  \(\Delta^\vee\) and \(\omega^{-1}\), and likewise for `IsKPSegmentHead`.
- `KPCuspidalSegment.contragredientFormulas_of_dualSwapped`: under the same two
  assumptions on \(\Delta^\vee\), the proposition `KPSegmentContragredientFormulas` holds
  for \(\Delta\). The first conjunct, that \(\Delta^\vee\) is a cuspidal segment, has
  the witness `KPCuspidalSegment.contragredient`.

## Proof

The reverse clause is `KPSegment.ascendingInductionContragredient` applied to the
admissible base (`KPCuspidalSegment.base_isAdmissible`) and its irreducibility.

For the socle clause, let \(Z\) be the irreducible socle of the induction \(P\) of an
ascending tensor \(\tau\) of \(\Delta\) at \(\omega\). The reverse clause gives a
descending tensor \(\tau_v\) of \(\Delta^\vee\) at \(\omega^{-1}\) and an isomorphism
\(P^\vee\cong P_v\), where \(P_v\) is the induction of \(\tau_v\).
`KPSegment.exists_ascendingTensor_of_descending` gives an ascending tensor \(\tau_a\) of
\(\Delta^\vee\) at \(\omega^{-1}\); let \(P_a\) be its induction. The assumption on
\(\Delta^\vee\) gives \(Y\), the irreducible socle of \(P_a\) and the irreducible head of
\(P_v\). \(P\) is admissible (`KPSegment.ascendingInduction_isAdmissible`) and the cover
has cofinal compact open subgroups (`kpCover_compactOpenCofinal`).
`IsIrreducibleSocle.admissible_contragredient` then makes \(Z^\vee\) the irreducible head
of \(P^\vee\), hence of \(P_v\). Uniqueness of the irreducible head
(`IsIrreducibleHead.nonempty_headEquiv`) identifies \(Z^\vee\) with \(Y\), so \(Z^\vee\)
is the irreducible socle of \(P_a\) (`IsIrreducibleSocle.of_targetEquiv`). With the
witness \(\tau_a\), this is `IsKPSegmentSocle` for \(\Delta^\vee\) at \(\omega^{-1}\). The
head clause exchanges socle and head.

For `kpSegmentContragredientStatement_of_socleHead`, the dual segment \(\Delta^\vee\) is
cuspidal, so `KPSegmentSocleHeadStatement` applies to it with the components of
`Δ.contragredient.property`. Its two conclusions are the two assumptions of
`KPCuspidalSegment.contragredientFormulas_of_dualSwapped`. The final theorem
`kpSegmentContragredientStatement` supplies `kpSegmentSocleHead`.

The degree, shape and length fields of `KPSegment.contragredient x` are
definitionally those of \(x\). Some hypotheses spell them over \(\Delta^\vee\) and others
over \(\Delta\). Elaboration also replaces instance proofs by auxiliary lemmas, which
differ between statements. The tactics `kp_expand_aux_proofs`, `kp_normalize_at` and
`kp_normalize_goal` rewrite both to a common syntactic form before the terms are compared.
Each rewrite replaces a type by a definitionally equal one, and the kernel checks the
final proof terms.

## Source

E. Kaplan, E. Lapid and J. Zou, *Classification of irreducible representations of
metaplectic covers of the general linear group over a non-archimedean local field*,
Represent. Theory 27 (2023), [doi:10.1090/ert/659](https://doi.org/10.1090/ert/659),
§7.1, Definition 7.1 and Proposition 7.2, p. 1082 (PDF p. 42). The proposition lists the
identities \(\Pi(\Delta)_\omega^\vee=\overleftarrow{\Pi}(\Delta^\vee)_{\omega^{-1}}\),
\(Z(\Delta)_\omega^\vee=Z(\Delta^\vee)_{\omega^{-1}}\) and
\(L(\Delta)_\omega^\vee=L(\Delta^\vee)_{\omega^{-1}}\) after the socle and cosocle
assertions, "as in the linear case". The deduction above is the linear argument: duality
exchanges subrepresentations and quotients of admissible representations, and the socle of
one product of \(\Delta^\vee\) is the cosocle of the reversed product.

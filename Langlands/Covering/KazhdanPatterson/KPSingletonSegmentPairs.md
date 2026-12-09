# A segment of length two commutes with a one-member segment at either end

For a cuspidal segment \(\Delta\) of the Kazhdan–Patterson cover, \(Z(\Delta)_\omega\) denotes the
segment socle (`IsKPSegmentSocle`); `KPSegmentsCommute Δ₁ Δ₂` says that all products of
\(Z(\Delta_1)\) and \(Z(\Delta_2)\), in both orders, are irreducible and isomorphic.

## Results

- `IsKPSegmentSocle.uniformJacquet_tensor`: the uniform Jacquet module of \(Z(\Delta)_\omega\) is a
  metaplectic tensor product of the members of \(\Delta\), for every comparison (Kaplan, Lapid and
  Zou, Proposition 7.2).
- `kpSegmentsCommute_singleton_first`: for \(\Delta_1=[a,a+1]_\rho\) and a one-member segment
  \(\Delta_2\) weakly equivalent to \(\rho\nu_\rho^a\), \(Z(\Delta_1)\) and \(Z(\Delta_2)\) commute.
- `kpSegmentsCommute_singleton_last`: the same for \(\Delta_2\) weakly equivalent to
  \(\rho\nu_\rho^{a+1}\).

These are the two cases of Lapid and Mínguez, Lemma A.6 (for \(Z\)), for the covers.

## Proofs

For the first member: after identifying the uniform Jacquet modules of \(Z(\Delta_1)\) and
\(Z(\Delta_2)\) with the words \((\rho\nu_\rho^a,\rho\nu_\rho^{a+1})\) and \((\rho\nu_\rho^a)\)
(`IsKPSegmentSocle.uniformJacquet_tensor` and the weak equivalence),
`kpLine_first_isIrreducible` shows that the product \(Z(\Delta_1)\times Z(\Delta_2)\) is irreducible,
and the commutation of irreducible products (`kpIrreducibleProductCommutationFor`) gives the
irreducibility of, and the isomorphism with, the product in the other order.

For the last member: the contragredient segments \(\Delta_1^\vee\), \(\Delta_2^\vee\) (for the
inverse central sign) are in the configuration of the first case
(`KPCuspidalSegment.weakClassAt_contragredient_eq`), and `kpSegmentsCommute_of_contragredient`
transfers the commutation back.

## Sources

- E. Lapid and A. Mínguez, *On parabolic induction on inner forms of the general linear group over a non-archimedean local field*, Selecta Math. (N.S.) 22 (2016), 2347–2400, Appendix A. Lemma A.6.
- E. Kaplan, E. Lapid and J. Zou, *Classification of irreducible representations of metaplectic covers of the general linear group over a non-archimedean local field*, Representation Theory 27 (2023), 1041–1087. [doi:10.1090/ert/659](https://doi.org/10.1090/ert/659), Propositions 7.2 and 7.4.

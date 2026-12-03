# From one finite-place Speh datum to every finite-place datum

The theorem `generalLinearResidualSpehDatumExistenceReduction` proves
`GeneralLinearResidualSpehDatumExistenceReductionStatement` in
`Langlands.Automorphic.DiscreteHeckeIsolation`.

Fix a realization of a noncuspidal discrete summand with automorphic operator
subquotient `Q`. The existence hypothesis supplies a finite induced constituent
description of `Q`, together with a normalized cuspidal realization `S`, an integer
`m > 1`, and the multiset equality with the twists of `S` by the Speh characters.

The proof applies `Langlands.Global.cuspidalSupportUniqueness.{0, 0}` to the arbitrary datum
and to this witness. The resulting equivalence `e` of the sets of block indices identifies
their cuspidal classes pointwise. By `Multiset.map_map`, first mapping the multiset of all
indices by `e` and then taking the witness classes gives the multiset of the arbitrary datum.
`Multiset.map_univ_val_equiv` replaces the reindexed multiset by the multiset of all indices
of the witness datum. Composing with the witness's equality gives the Speh multiset, including
multiplicities.

The analytic input is `GeneralLinearResidualSpehDatumExistenceStatement`. The comparison
uses the finite-place form of Getz–Hahn, Corollary 10.7.3, which the Library derives from
Jacquet–Shalika, Theorem (4.4), in
`Langlands.Global.Factors.CuspidalSupportUniquenessProof`.

# Covering charts with comparison on the chosen row

MW VII.5.8–9, pp. 828–833, uses the two applications of stable covering
at a single descended triple. The numerical hypothesis for the
nonstandard step depends on the host, as in VI.5.8, pp. 703–704.
`DescentEndpointChartsStatement` states the conditional passage from
these charts to `DescentEndpoint.Rows` with equality of the two row
values, the input for the adjusted sums in `DescentEndpointStatement`.

`DescentEndpoint.Charts` keeps the centralizer data, product extensions,
decomposition, local normalization, realization and orbital formulas
of `CoveringApplication.Charts`. It uses the same model with pullback
`N.pull` and form `CoveringGerm.form r`. In place of the strict bound
it records `Q h t r` at the actual occurrence `t` over `h`, with the
same row `r` as the two charts. The parameter diagrams, descent germ
hypothesis, principal support and the comparison lemmas for covering
and its coefficients remain explicit premises.

The application must show that this evidence gives one of two cases.

* `Diagonal r.model` gives the correspondence by the identity part of
  `NonstandardScalarIdentityStatement`, in the common coordinates of
  MW III.6.1–3, pp. 375–383. The first part of `DescentEndpointStatement`
  then gives the row equality. This case requires no induction.
* For some exclusive endpoint `n`, `M.Below n` and `inductionBound r.T < n`
  give the correspondence at the good set of places of `r`. Substitution
  for a singleton family gives the row equality. In particular, taking
  `n` one above the host dimension requires the comparison through that
  dimension already.

The correspondence also supplies the nilpotent tensor realizing the
first chart. Applying the zero-row pairing of `CoveringGermStatement`
to its expansion gives geometric support and identifies the pullback of
the form to raw tests. These are the two uses of the strict induction
hypothesis in passing through the germ calculation to the branch
calculation. The regular branch identities and the covering pullback
then give `Product.Laws` at `B.rows h x t`. The centralizer comparison
gives `DescentCorrection.Covering` at `t.val` for the original test `f`.
There is no need to select an occurrence from an empty fibre.

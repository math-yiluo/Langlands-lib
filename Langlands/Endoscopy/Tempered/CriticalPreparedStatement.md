# Source data for the three critical cases

`CriticalPreparedStatement` connects the simultaneous comparisons of
`CriticalTraceStatement` to `CriticalRow.Supply`. It works at a fixed
assembled row with degree facts, a simple family, one site, the
homomorphism into its datum group and a realization of the row there.
The endoscopic index and the group of the ambient matrix L-group lie
in `Type`. Fix the finite-place product, adjoint sign and sigma inputs.

The hypotheses are `CriticalTrace.Ready` at the row's linear parameter
for one family of predictions and `CriticalRow.Branches` for the same
tests. The test predicates are abstract in this implication.
`CriticalTraceStatement` supplies `Ready` for `atExpansion` from its
own analytic hypotheses, including `atTwist`. With that choice,
`regroup` asks for the regular and elliptic regroupings and descent,
and `other` asks for the proper remainder formula. This implication
does not verify either test.

## The branch hypotheses

* In the regular case with at least two indices, supply simple twist
  data and a block realization with local models at the selected site.
  Require `other` everywhere else. Give a finite cover of the contributing
  sites. For Mok require a subsingleton outer group at the selected site
  and `Half` on the cover. For each selection, surjectivity witness and
  allowed index, the local input chooses a tested index, unchanged except
  for the permitted Mok choice. Given the kernel and splitting tests and
  determinant and projection maps, it supplies local forms. For compatible
  component forms and joint tests it requires `regroup`, the critical
  packet and its realizations, spectrum, relative labels, kernel
  coordinates, inducing data and the spectral factorization.
* The single plane and its connected companion use a presentation of the
  table and the corresponding selection and local-form conditions.
  `CriticalTrace.Pair` orders the plane first. At a plane row one supplies
  the companion with its generic parameter. At a companion row one
  supplies the plane, including its singleton signs, determinant,
  rotations, kernel and packet data and the unitary restriction on the
  signs. The two distinct sites need simple twists, inner lifts, block
  models and `regroup` at **both** sites. `other` is required only outside
  the pair. The plane has the spectrum, relative labels and inducing
  hypotheses. The companion has a rank-one block, connected parameter
  centralizer and the specified action and decomposition. The finite
  cover, conditional half-weight data, inner-product preservation,
  product identities, finite range and factorization after decomposition
  remain explicit.
* In the remaining exceptional cases choose a selection, an index and
  simple twist data. Require a block model and `regroup` at the selected
  site, `other` off it, a finite cover containing it and the subsingleton
  outer group in the unitary case. Given the surjectivity and model
  choices, the local forms must give the rank-one block and the packet,
  expansions, activity, finite range and localization data at the
  specified coefficient.

The case split comes from Arthur, *The Endoscopic Classification of
Representations* (2013), §6.4, pp. 330–332 and Mok, *Endoscopic
Classification of Representations of Quasi-Split Unitary Groups*,
arXiv:1206.0882v5, §7.4, pp. 201–204. For the paired calculation see
Arthur, Lemma 5.2.2, pp. 267–268 and Mok, §6.2, pp. 162–163. The
separation of the trace inputs from the local branch data is internal
to the formalization. Existence of those local data for every row
remains a separate question.

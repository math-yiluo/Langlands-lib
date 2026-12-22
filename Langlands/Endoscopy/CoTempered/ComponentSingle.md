# The full terminal comparison from assigned Levi terms

`DualImages.ofGeometricTerms` constructs the images of a splitting using
the full terminal functor in degree \(|p|+d\), corrected by one quotient
character. Here \(p\) is the stable set of removed roots and \(d\) the
Levi degree. `ofGeometricTerms_total` proves that the underlying total
map is the original connected comparison. With stability under retracts,
`fullEndomorphisms_of_geometric_terms` gives `AubertModel.FullEndomorphisms`
on this comparison. Both constructions use the operator model's chosen
identification.

This is a conditional calculation for the single-piece case of AGIKMS
(arXiv:2410.13504v3), Proposition B.3.2(2a). Its inputs include a connected
comparison as in Theorem B.2.3(5), a regular specialization of that
comparison, and the geometric terms described below. The remark following
Corollary B.3.3 motivates computing the outside action separately.

## The calculation on a fibre

`GeometricTerms` uses an ambient test on the identity subgroup and an
outer test on the full Levi. It requires the following for each ambient
test.

* Each stable ambient term expands as a sum of common weights indexed by
  minimal representatives and their simple intersections with the inducing
  Levi in the folded Coxeter system.
* The weights for the longest representative are the Levi terms on the
  translated restriction of the Levi test.
* The character of the assigned Levi coefficient on this test equals
  the twisted trace of the target on the ambient test.

The last equality is the constant term input and carries no sign.
`Fibre` additionally requires realizations and the exactness and
admissibility data for the two complexes. It uses the support rank,
`Computes` and the stable virtual sum of the Levi assignment, with
`CenterRanks.levi` giving the two Levi center ranks.

`outside_assigned` equates the Levi terminal twisted trace with the
assigned character multiplied by the Levi correction. It extracts this
sign by comparing the terminal Euler identity with the outer virtual sum
of §4.2. This proves the coefficient identity needed by
`ComponentEuler.trace_of_expansion`. Folded cancellation supplies the
orientation of \(p\). `CenterRanks.normalize` combines it with the Levi
correction, leaving only the ambient center correction, including when
an exchanged fork is removed.

## Specialization and summands

`GenericFibres` asks for this calculation near zero away from zero when
both restrictions are irreducible. `generic_trace` then gives the traces
needed to specialize the comparison. The hypotheses on the deformation
are those of `TerminalComparison.Specialization`, and the range of the
restriction homomorphism must contain the identity subgroup.

For each special-fibre label, `LabelTerms` requires the two virtual trace
formulas, the rank and assignment computation, and `ExactTerminal`.
`assigned_label` applies `summand_of_terms` to the terminal representation
itself. The resulting correction is the same as on the total comparison.
The source identifications and the indexing of the assigned dual labels
are supplied with the splitting. `ofGenericTrace` now transports all
its maps by one additive functor. In conjugating endomorphisms the common
character cancels.

The geometric identities, rank interpretation, connected comparison and
regular family must still be established in an application. No regularity
of the restriction at the special fibre is needed.

## Root and carrier universes

The ambient and Levi root indices may be in independent universes.
For `DualImages.ofGeometricTerms`, with group universe `g` and ambient
root universe `i`, the representation carriers use `max g (max i r)`.
The full terminal functor then has the same source and target category.
In particular, a rational chart can use its own roots in universe `g`
and carriers in `max (g+1) v` by setting `r` to `max (g+1) v`.

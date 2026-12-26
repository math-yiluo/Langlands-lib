# Multiplicity spaces and traces in an ordinary Hecke fibre

This module proves the first two clauses of `HeckeMultiplicityStatement`
(module `HeckeMultiplicity`). These are the positivity of finite
multiplicities and the expansion of the trace of the fibre operator as a
multiplicity-weighted sum of single-copy characters. This is the single-group
trace expansion used in passing from (3.4.13) to (3.4.14) in Arthur, *The
Endoscopic Classification of Representations*, pp. 151–152. Compare Mok,
*Endoscopic classification of representations of quasi-split unitary groups*,
arXiv:1206.0882v5, (4.3.25)–(4.3.26), pp. 97–98.

## Equal subspaces

`summandCompression_congr` says that compressions of an operator $B$ to equal
complete subspaces $W=W'$ are trace class together and have the same trace.
The proof substitutes the equality. Stating it separately lets the proofs
below pass between an isotypic part `a.val` and the form
`isotypicPart ρ hρ P.space` produced by `fixedIsotypicTrace`. A direct
rewrite would also have to transport the completeness instance of the
subspace.

## Positivity of multiplicities

For a norm-preserving representation $\rho$ and a pointed irreducible $P$:

* `point_mem_multiplicity`: the unit vector of $P$ lies in the multiplicity
  space `multiplicity hρ P`. It is the image of the unit vector under the
  inclusion of $P$, which is an intertwiner with values in the whole space
  (`L2Factorization.subtype_mem_intertwiners`).
* `nontrivial_multiplicity_of_pointed`: the multiplicity space is therefore
  nonzero, since the unit vector has norm one.

This is the argument of `NormalizedDiscrete.nontrivial_multiplicity` in the
module `HeckeFiniteMultiplicity`, stated here for an arbitrary representation
so that the present module does not import that one.
`HeckeDiscrete.nontrivial_multSpace` specializes it to `D.regular` and the
copy `D.copyOf a`. `HeckeDiscrete.mult_pos_of_finiteDimensional` concludes that
`D.mult a`, the `finrank` of `D.multSpace a`, is positive when the
multiplicity space is finite dimensional (`Module.finrank_pos`).

## The trace on one isotypic part

`HeckeDiscrete.copy_trace` assumes that the compression `D.partOp a f` of the
canonical integrated operator $B$ to the isotypic part $a$ is trace class. It
concludes that the compression `D.copyOp a f` to the chosen copy is trace
class, and that
$$\operatorname{tr} B_a = m(a)\,\chi_a(f),\qquad m(a)=\texttt{D.mult a},\
\chi_a(f)=\texttt{D.character a f}.$$
The proof applies `fixedIsotypicTrace` with the identity twist:
$\theta=\mathrm{id}$, $\omega=1$, and the identity isometries of the whole
space and of the copy. The hypotheses are `twistCovariant_refl`,
`isTwistedSelfIntertwiner_refl` and the membership of $B$ in the bicommutant
of the canonical action (`canonicalIntegratedAction_mem_bicommutant`). The
isotypic part spanned by the copy is $a$ by `Ordinary.TraceTerm.part_model`, which
gives trace class of the compression to that part through
`summandCompression_congr`. Composition with identity isometries is removed
by extensionality. `twistedMultiplicityOperator_refl` identifies the operator
induced on the multiplicity space with the identity, and
`operatorTrace_id_eq_finrank` gives its trace as the `finrank`. This is the
argument of `identityTwistStatement_of_fixedIsotypicTrace` in the module
`IdentityTwistProof`. Applying `fixedIsotypicTrace` directly also provides
trace class of the compression to the copy, which the statement
`IdentityTwistStatement` does not record.

## Summation over the fibre

`HeckeDiscrete.hasSum_partTrace` concerns the fibre operator
`D.operator q t c f`, the compression to `SelectedTrace.space (D.parts q t c)`.
If it is trace class, then every compression `D.partOp a f` with $a$ in the fibre
is trace class, and their traces have unconditional sum equal to the trace of
the fibre operator. This is
`hasSum_trace_summandCompression_of_closure_iSup`. Distinct isotypic parts are
orthogonal (`Ordinary.TraceTerm.pairwise`), and the selected space is by definition
the closure of their span.

`HeckeDiscrete.fibreTrace` combines this with `copy_trace` for each part of the
fibre and rewrites the summands as $m(a)\,\chi_a(f)$.

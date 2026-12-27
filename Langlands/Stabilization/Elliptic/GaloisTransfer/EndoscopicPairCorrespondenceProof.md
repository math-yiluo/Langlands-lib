# The fibre of a regular elliptic pair

`GaloisTransfer.endoscopicPairCorrespondence` proves
`GaloisTransfer.EndoscopicPairCorrespondenceStatement`, the comparison
and multiplicity assertions of Kottwitz (1986), Lemma 9.7, pp. 396–397,
for strongly regular representatives. The input includes a preimage
$z$ of the pair $p$ in a fixed triple $A$.

The proof applies `PairCorrespondence.of_comparison` with two inputs.

* `ExtensionDatum.out_finite` applied to
  `UntwistedOutFiniteProof.untwistedOutFinite` gives finiteness of
  `A.D.Out` using algebraicity and reductivity from the ambient dual model.
* `galoisTripleComparisonReduction` applied to `dualIsomorphismRealization`
  for matrix L-groups gives both comparison clauses for $A$ and each
  target triple $B$. A datum isomorphism has a rational realization,
  and two realizations differ geometrically by an inner automorphism
  exactly when the quotient of the matrices lies in `B.D.outKernel`.
  This argument uses only existing triples and individual lifts in
  the embedded extensions.

Quasi-splitness gives the connected reductivity required by
`of_comparison`. The hypothesis on the simply connected derived groups
is retained in the statement. The deduction from the given preimage
does not use it.

In `of_comparison`, comparing the two torus identifications of preimages
gives a datum isomorphism, whose realization transports the stable class.
Conversely, transporting the first identification and its parameter
along a realizing isomorphism gives a preimage. Strong regularity makes
the stabilizer act trivially on the torus, giving uniqueness up to
`InnerRelated`. This means that the two rational isomorphisms differ
by an inner automorphism over the algebraic closure, hence by a
rational adjoint point. For $B=A$, two representatives of the same
outer automorphism have quotient in `A.D.outKernel`. Their realizations
are therefore inner related and transport $z$ to the same stable class.
Conversely, uniqueness and the same kernel criterion give injectivity,
and comparison with
every preimage gives surjectivity. The resulting equivalence has graph
`OuterTransport` for the fixed $z$, hence the fibre is finite with
cardinality $|\operatorname{Out}(A)|$.

# A single unipotent coefficient at each contributing rational class

This is a conditional derivation of invariant descent and its noncentral
quasi-split application to Arthur, *A stable trace formula II. Global
descent formulas*, §1, (1.4) and (1.8). The ordinary inputs come from
*A stable trace formula I. General expansions*, §2, (2.4)–(2.6). The
coefficient families belong to a resolved simultaneous system with raw
families. The quasi-split application uses the normalization of the
elliptic recursion of I, §7.

## Local and global inputs

Let $q:G\to Q$ be a global central extension over a number field. Assume
`DescendantLevelsStatement` and `UnipotentRawProjectionStatement`.
For a finite set $S$ containing the infinite places take a case in the
system with central torus the kernel of $q$, and an admissible ordinary
basis label $e$. The raw source specifies the levels, unramified
character condition and raw function. Assume its central projection at
$e$ if $e$ is elliptic and nonunipotent. For an elliptic unipotent label
the raw source gives the projection. For a label outside the elliptic
set the measured descent argument uses vanishing.

At each bounded representative of the rational fibre assume a
`SystemSlice` with finite local unipotent class sets and
[`OrdinaryDescent`](OrdinaryPairComparison.md). In particular the
descendant belongs to the same system. The slice includes the Jordan
and basis data, the ordinary germ comparison and compatibility with
the lifted action. The ordinary descent input compares quotient
measures on matching tests and gives the raw relation for the two
specified raw functions. These are substantive hypotheses.

## Construction and consequences

`SystemSlice.measuredOfFixed` works whenever lifted conjugation
[fixes unipotent classes](FixedUnipotentClasses.md). The level theorem
and admissibility give the hyperspecial descendant levels. Finiteness
provides the representatives. The raw source and unipotent projection
give the measures and ratios for the pure rational rows. The fixed
class criterion supplies transport and preservation of these rows
directly, without a further orbital normalization assumption on local
classes lacking a global representative. Ordinary descent gives the
comparison after changing to the chosen measures.

Suppose now that $Q$ has simply connected derived group in every
component. Connectedness of each relevant full centralizer gives the
fixed class condition. `MeasuredSystem.ofSimplyConnectedDerived`
assembles the measured slices, retaining the ambient levels and raw
function. At a contributing class the rational component denominator
is one and the local orbit is a singleton. Thus
`InvariantSum.singleInvariant` takes the invariant elliptic coefficient
at the Jordan coordinate there, and is zero off the support of the
weight. `inner_eq_singleInvariant` identifies it with the full inner sum.

`MeasuredSystem.eventually_of_simplyConnectedDerived` uses the outside
class number theorem to obtain bounded representatives for all
sufficiently large $S$, uniformly before choosing the case. Measured
descent, invariance of the weights under a change of representative
and the preceding singleton calculation give finite support and
$$
 a^G_{\mathrm{ell}}(e)
 =\sum_c i^Q(S,c)\,\mathrm{singleInvariant}(c)
$$
for any choice of the outer representatives, with levels the image
under $q$ of the ambient levels. Under the induction hypothesis of II,
§1, p. 15, and `Y.Smaller` for the contributing slices, comparison on
the descendants and the [endoscopic singleton
calculation](SingleRational.md) identify `singleInvariant` with
`singleInner`, which uses the endoscopic descendant coefficient.

`TrivialQuotient.eventually_single_of_quasiSplit` takes the identity
extension, so the levels are the original levels. Assume also that
$G$ is quasi-split, the semisimple part is noncentral,
`DescendantDimensionStatement` holds and the stated induction
hypothesis holds. The dimension comparison gives `Y.Smaller`. The
quasi-split normalization in `coefficientRecursion` identifies the
ambient endoscopic elliptic coefficient with the invariant one. This
gives (1.8) in this case with arbitrary outer representatives. Induction
is used only for the descendants.

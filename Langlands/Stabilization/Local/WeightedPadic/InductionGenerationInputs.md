# Reducing generation to induction from irreducible tempered pairs

`Generation.Reduction` is an internal sufficient criterion for
`InductionGenerationStatement`. It splits the simultaneous generation problem
of `InductionGeneration` into six assertions. The point of this variant is
to descend only when the ordinary irreducible representation itself can be
presented as an induction, with compatible twisted operator. This makes it
possible to ask for a single term at each descent step. The statements here
are proposed intermediate results. In particular, finiteness for the pairs
defined below is an additional assertion to be proved.

## Data and parameter changes

Fix a rational twisted source $X$ over a nonarchimedean local field. The
six assertions assume characteristic zero and admissibility of the ambient
character, and use the same universe for the representation spaces throughout.

* A `Chart X` is the geometric and lattice part of a `TemperedInducingFamily`.
  It gives a source $N$ with admissible character, a `SourceLevi` in $X$ and
  full lattice coordinates $d$ for the twisted height image of $N$.
  A `Series` adds an ordinary-irreducible `TemperedOmega` of $N$ and an
  action with the restriction and induction witnesses of `TwistedInduction`.
  The ambient induced representation may be reducible.
* `FromSeries τ S` identifies the ordinary representation of $τ$ with the
  induction at zero by an intertwining linear equivalence carrying the
  twisted operator to a nonzero scalar times the induced origin operator.
  `Primitive τ` requires ordinary irreducibility and excludes such a
  presentation with strictly smaller Lie dimension of the inducing group.
  It makes no assertion about occurrence as a proper constituent of an
  induction.
* `twistClass d σ` is the set of pairs equivalent to an imaginary twist of
  $σ$ by the phase of $d$ applied to the twisted height. Again a nonzero
  scalar is allowed on the twisted operator. `Visible H τ` means that the
  ordinary representation has a nonzero $H$-fixed vector.
* `Pullback g f` asks for a constant $c$ in $\mathbb C$, a translation $t$,
  a dual pair of additive maps $p,r$ as in `DualProjection`, and a lattice
  element $y$ such that, simultaneously for every parameter,
  $$g(ν)=c\,e_y(ν) f(t+rν).$$
  Here $e_y$ denotes `phase y`. The lattice map goes from the lattice of
  $f$ to that of $g$. These are the operations in `inducedFamilySpan`,
  including a complex coefficient.

## Premises of the reduction

1. `PrimitiveFiniteness` asks for finitely many distinct sets `twistClass`
   of primitive pairs visible at any one compact open level, for every
   choice of full lattice coordinates.
2. `FiniteCharts` asks for a finite list of charts whose Levis contain the
   same maximal split torus over the field. Every series must be a pullback
   on traces of a series in this list with the same inducing Lie dimension.
3. `InStages` applies when the pair inducing a series has a `FromSeries`
   presentation in its own group. It asks for a series in the ambient group
   with the Lie dimension of the innermost inducing group, from which the
   original trace family is a pullback.
4. `TemperedInduction` asks at every parameter for an ambient tempered pair
   realizing the induced trace distribution and having ordinary representation
   equivalent to the induced action. The latter condition allows comparison
   of fixed vectors even when a trace vanishes.
5. `IdentityInduction` asks for each ordinary-irreducible tempered pair's
   trace to be an induced trace at zero. A full-group chart is the intended
   construction. The assertion only requires existence of a chart.
6. `IrreducibleSpan` asks that every tempered twisted trace belong to the
   complex span of the traces of ordinary-irreducible tempered pairs on the
   same source.

`Reduction` states that these six premises imply the full generation
statement. Its design comes from the four conclusions of
`InductionGeneration`. The first four premises are intended to give a
family of representatives with a common torus and level finiteness and to
reduce arbitrary inducing families to it by descent in Lie dimension. The
last two premises connect the family assertion to the span of individual
traces. This choice of intermediate assertions is internal to the reduction,
without an identification of `Primitive` with any classification of
elliptic data.

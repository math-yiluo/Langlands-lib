# Two bounds for standard cocharacters

Let $x$ be a standard cocharacter and $z$ a central point of the corresponding
Levi whose ambient value is $x(\varpi)$. Two estimates on this ray enter the
coefficient argument.

* `norm_centralExponent_le_one_standard` gives $|\chi(z)|\leq 1$ for every
  full-center exponent of the normalized Jacquet module under the represented
  closed cone condition. Following `CasselmanSufficiencyAssembly`, use the
  standard geometric presentation and transport the exponent across the
  actual equalities of Levi and radical point groups. Restrict to the split
  component. The standard lift of $x$ has uniformizer value mapping to $z$,
  as seen by composing cocharacters. `TemperedChamber` gives nonnegative
  pairing on the lift, so the residue-cardinality formula gives the bound.
* `one_lt_norm_inverseHalf_standard` shows that the inverse half modulus at
  $z$ has norm strictly above one when there is an omitted simple root.
  Its root subgroup supplies a nonidentity radical point. Using the dynamic
  realization and `cocharPoint_oppositeBasis`, choose a compact open subgroup
  excluding that point. The square of the norm is the Iwahori index. As in
  the index argument of `KPMaximalRay`, if this nonzero index were one,
  conjugation on the compact radical piece would be onto. A power of the
  contracting element sends the excluded point into the piece, and induction
  back through these conjugations would put the point in the subgroup.

The modulus estimate requires no assumption on the representation. It will
supply strict decay when the exponent bound is an equality.

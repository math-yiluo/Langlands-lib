# Comparing terminal representations through their sections

`Langlands.Aubert.CutComplex.Diagram.SectionFamily` specifies a section model
for every term of a diagram. If the value of a section at a group element is
represented by $v$, its image under a transition must have value represented
by the same $v$ at that group element. This condition expresses the pointwise
quotient rule for induction–Jacquet terms.

The comparison results assume a topological group isomorphism and a compatible
linear equivalence on initial representations. The group isomorphism must
match both the inducing subgroups and the subgroups defining coinvariants.

* For a relabeling of cuts by an order isomorphism, `reindex` constructs a
  `ReindexComparison`. At each group element one lifts a section value to a
  representative, then lifts that representative along the given equivalence.
  The rule `SectionModel.compare_eval_proj` and the transition condition
  identify the two values after the transition. Extensionality of sections
  finishes the square. `terminalEquiv` applies the resulting equivalence of
  quotients in the same degree and checks equivariance on generators.
* For a concatenation of the two orders, `tensor` uses the product section
  model, with the compactness and group hypotheses of `SectionModel.prod`.
  On a pure tensor one chooses representatives separately and lifts their
  tensor along the given equivalence. The projection and evaluation formulas
  for the product give compatibility with transitions in both factors.
  `terminalSurjection` applies the resulting `TensorComparison` to obtain a
  surjection from the quotient in degree $i+j$ to the pullback of the
  external tensor of the quotients in degrees $i,j$. To prove it intertwines
  the actions, the proof reduces to generators, splits their indices, and
  uses tensor induction and the generator action formula.

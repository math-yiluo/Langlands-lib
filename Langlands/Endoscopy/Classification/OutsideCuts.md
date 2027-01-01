# The outside vector in the comparison on the span of cuts

`OutsideCutsStatement` is a reduction for Arthur §7.4 and Mok §8.4, at the
passage from a restricted comparison to positivity. Fix an assembly and an
ordinary average for the specified pair signs. The cut comparison theorem,
the complementary witness theorem and its inputs are hypotheses.

`CutGenerators` requires a function $Y(f,t)$ of the distinguished and
auxiliary tests. On tuples of identity squares it is a transfer product at
some common positive scale, allowed to depend on the tuple. For every
complementary tensor $s$ of local identity tests with a remaining square
there must be a single component vector $O$ with two properties.

* `CutPairs` puts the pair consisting of the global test built from
  $(f,t,s)$ and the vector $z\mapsto O(s_\psi+z)Y(f,t)(z)$ in `cutSpan`
  for every such tuple. The same linear combination applies to both
  entries of the pair. Here $s_\psi$ denotes the Arthur element.
* $O(0)$ is the product of local values times the normalized remaining
  trace sum for that tensor.

Assume the covering, tensor span, admissibility, finite local sources and
remaining trace data of the complementary construction. Then there exists
a single vector $O$ with $O(0)\ne0$ satisfying `OutsideSquares`. Thus for
every variable tuple of squares the shifted average with these outside
factors and suitable transfer product is nonnegative. The conclusion uses
the ordinary trace on the given discrete spectrum. The construction of the
ordinary average and the matching of pure tensors with the cut data are
separate inputs.

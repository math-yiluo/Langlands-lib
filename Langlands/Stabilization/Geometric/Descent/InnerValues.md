# Independence of the coefficient at one rational class

This is a consequence of the rational sum in Arthur, *A stable trace
formula II. Global descent formulas*, §1, (1.4), for a quotient with
simply connected derived group. It concerns varying the lift and the
descendant data while retaining a single resolved coefficient system,
its raw families and the ambient case.

Fix an ordinary label \(e\) and a rational class \(d\) in the fibre of
its semisimple part. `InnerSlice.Realizes` relates \(d\) to \(z\)
if some bounded lift and some `InnerSlice` at that lift satisfy
`Compares` and give \(z\) as the invariant elliptic coefficient of the
unipotent coordinate. This includes the finite local class hypothesis
and the ordinary comparison on pairs from the descent in Arthur,
*A stable trace formula I. General expansions*, §2, pp. 27–30.

`descent` starts with a function \(f\) realized at every class of
nonzero weight. It assumes admissibility, the ambient raw projection
for a nonunipotent elliptic label, descendant levels and the unipotent
raw projection. Choose witnesses at all contributing classes. Using
`toSystemSlice` and `MeasuredSystem.ofSimplyConnectedDerived` gives the
measured descent for these witnesses. Connectedness reduces the inner
sum to one coordinate, identified by `term_coordinate`. Replacing the
outer representatives preserves the weight. Thus for every such choice
the function \(d\mapsto i(d)f(d)\) has finite support and
\[
   a^G_{\rm ell}(e)=\sum_d i(d)f(d).
\]

`independent` replaces just \(f(d)\) by the value for another compatible
lift and slice at \(d\). The new function still satisfies `descent`.
The two weighted functions have finite support, so the sum of their
difference is zero. Its only possible nonzero term is the one at \(d\).
The bounded lift makes \(i(d)\ne 0\), giving equality of the two values.
This proves independence of the scalar, without identifying the
different descendant groups or their bases.

`endoscopic_eq` uses the induction hypothesis of Arthur II p. 15 for a
noncentral semisimple part. The dimension hypothesis places this
descendant strictly below the ambient group. Its raw source gives a
presentation of the central torus as a kernel, so the induction hypothesis
applies to precisely the given coefficient case. The support conditions
of the recursion of Arthur I §7 extend comparison to the full unipotent
basis. In particular the endoscopic and invariant coefficients of the
chosen coordinate agree. This last argument uses no comparison at the
ambient group.

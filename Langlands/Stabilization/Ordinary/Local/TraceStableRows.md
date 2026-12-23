# Concrete stable rows for weighted germs

`TraceStableRowsStatement` identifies the stable coordinates of `Langlands.Stabilization.Local.Weighted.StableGerm` for ordinary orbital summation. The source is the stable lifting argument in Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, II.2.2, pp. 261–262, used here for the stable comparisons of Arthur, *A stable trace formula III*, §3. The result keeps the orbital normalizations in the projection and gives cutoffs even for compact sets of trace parameters.

At any place of a number field, take local test data, convergent orbital measures and representatives for stable summation. Write $A,B$ for the ordinary and stable orbital spaces. The function `stableCoefficients` uses the finite rows of `stableRows` on the full regular index set. Each rational summand carries the ratio of the row's weight to the weight at that summand. For any transfer $T$ realizing these rows,

* each weighted germ row is $T^*$ applied to the stable evaluation,
* `stableKernel` is $\ker T$ and `stableDual` is the image of $T^*$,
* `stableSpan` on any index set is the image under $T^*$ of the regular span in the stable dual space.

At a finite place take traces in any family of algebraic matrix representations trivial on the prescribed central subgroup. For any compact set of trace parameters, every neighborhood contains a smaller neighborhood for which each stable row lies entirely inside or outside according to its index, and multiplication by the characteristic function on regular evaluations is realized by a test in the ordinary quotient. This is `StableCutoffs`. Neither separation of semisimple classes nor finiteness of the trace family is required.

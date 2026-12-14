# Two direct products for adelic GL

`kpTraceNormSplit` identifies the full adelic general linear group of positive rank with the product of the positive reals and the determinant-norm-one subgroup. It uses the scalar section in `KPSplitCentreQuotientGeometry` and its determinant norm computation. The second projection is the normalization by this section.

For an injection from `Fin m` into the places, `kpTraceHead` evaluates an adelic matrix at the specified places. `kpTraceAdelicSplit` separates the product of these local groups from the kernel of evaluation. Its first projection on rational points is scalar extension at each chosen place. The second projection leaves every other coordinate unchanged. This works also for an empty list of places.

Both constructions use `TraceFormula.splitProjectionMulHomeomorph`. In the second one, the continuous section multiplies the one-place insertions in a list without repetitions. At a selected place exactly one insertion can contribute. Elsewhere all entries are the identity. These evaluations prove multiplicativity and commutation with the kernel by `kpAdelicGL_ext`.

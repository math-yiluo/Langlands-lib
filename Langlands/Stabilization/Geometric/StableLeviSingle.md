# A stable Levi class for one exceptional place

Each summand of the stable product formulas in Arthur, *A stable trace formula III*, §3, pp. 39–40, has a distinguished place $v$. The local stable Levi class $a$ there has a lift with projected support. The ordinary local classes $b_i$ have compact lifts, with $b_v$ unused. In the measured setting of [FullStableEpsilon](FullStableEpsilon.md) these conditions are `rowProjected` and `rowCompact`.

`exists_singleClass` constructs the unique class in `LeviQ` whose regular values are
$$
a(r_v)\prod_{i\ne v} b_i(r_i).
$$
Indeed, take local representatives by `rowProjected_lift` and `rowCompact_lift`. Their product lies in the generating span defining the Levi functions. `productTransform_single` computes its regular values. Injectivity of `leviRead` makes the resulting `singleClass` independent of these choices. The construction takes place before restriction to central height.

`distribution_singleClass` evaluates the class against any product of linear forms on the local stable quotients. A second application of `productTransform_single` replaces each regular value by the corresponding linear form.

Now take a prescribed stable basis element $\delta$, compatible Haar measures and regular normalization, and the hypotheses of `restrictLevi`. For a finite collection of such classes, with possibly different distinguished places and factors, `singleClass_interpolate` takes their span and applies [block_interpolate](StableBlockProducts.md). One finitely supported family of coefficients $c_j$ then gives the values of $\delta$ after restriction by the formula
$$
\sum_j c_j\, j_v(a)\prod_{i\ne v}j_i(b_i).
$$
Here each $j_i$ is a functional on the local quotient supported on the projected block in the sense of `nearBlock`. The coefficients are common to the specified collection.

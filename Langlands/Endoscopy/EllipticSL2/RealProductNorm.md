# A principal product for the relative norm character

Let \(K\) be a number field and \(E=K[\eta]/(\eta^2-d)\). For a normed
field \(B\) and its quadratic algebra, `modulus` is the character on
algebra units given by \(y\mapsto |\operatorname{N}(y)|_B\) with values
in \(\mathbb C^\times\). At a real place where \(d\) remains nonsquare
the norm of a unit is positive by `real_norm_range`. Thus the restriction
of the norm polynomial supplies the smooth function in `modulus_smooth`.

For \(x\in E^\times\), `principalPairs` takes the auxiliary section on the
images of \(x\) at the chosen real places. `mapTorus_hilbertMap` follows
from compatibility of scalar extension with the quadratic involution.
It identifies the projections of the pairs with the real coordinates of
the global point \(x/\bar{x}\) in `principalPairs_project`. At every
finite place \(v\), `finiteModulus` applies `modulus` to the image of
\(x\) over the actual completion, including when the algebra splits.

Assume the chosen real places are distinct, exhaust the infinite places
and all have nonsquare radicand. Put \(\rho_i=\mathrm{modulus}_i\).
Then `principal_product` states

\[
\left(\prod_{v\ \mathrm{finite}} \mathrm{finiteModulus}(x,v)\right)
 \mathrm{character}(\rho,\mathrm{principalPairs}(x)) = 1 .
\]

Indeed, `auxiliaryMu_section` evaluates the comparison character on
each section lift as \(\rho_i(x_i)\). By `norm_mapExtension` these
values are the real absolute values of \(N=\operatorname{N}_{E/K}(x)\),
and `finiteModulus_apply` gives the normalized finite absolute values of
the same element. Since \(N\ne0\), Mathlib's
`NumberField.FinitePlace.hasFiniteMulSupport` shows that only finitely many
finite factors differ from one. Reindex those places by their height-one
primes and the infinite places by the selected embeddings. Their infinite
multiplicities are all one, so `NumberField.prod_abs_eq_one` gives the
displayed formula. This is a specialization to the relative norm modulus
and to the indicated section lifts.

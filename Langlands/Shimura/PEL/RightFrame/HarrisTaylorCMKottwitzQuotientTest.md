# The test on the quotient by positive real scalars

Let \(G\) be the similitude group with multiplier \(\nu\), and let \(G_1\) be
the slice \(\lvert\nu\rvert=1\) in \(G(\mathbb R)\). The geometric side of
Kottwitz's compact trace formula uses conjugacy orbits in the quotient by
positive real scalars. See R. E. Kottwitz, *On the λ-adic representations
associated to some simple Shimura varieties*, Invent. Math. 108 (1992),
§4, printed p. 660, equation (4.1).

On \(G(\mathbb A_f)\), `KottwitzGlobal.finiteScale` is the homomorphism
\[
s_f(g_f)=\lvert\nu(g_f)\rvert_f^{-1/2}
\]
with values in the group of positive real scalars. Here \(\lvert-\rvert_f\)
is the finite idelic norm over \(\mathbb Q\). Multiplicativity and positivity
of the norm give the homomorphism laws. `finiteScale_diagonal` uses the
rational product formula to identify \(s_f(\gamma_f)\) with
\(\sqrt{\lvert\nu(\gamma_\infty)\rvert}\). The norm has trivial restriction
to compact subgroups, so `finiteScale_eq_one_of_mem_compact` gives
\(s_f|_J=1\) for any compact subgroup \(J\).

Suppose \(f_\infty\) transforms by \(\chi\) under multiplication by positive
real scalars. `finiteScaleCharacter` evaluates \(\chi\) on the scalar
\(s_f(g_f)\) in the real centre. For a finite test \(\phi\),
`orbitTest_eq_of_splitCentre` identifies `orbitTest` pointwise on the orbit
of each rational point with the single function on
\(G_1\times G(\mathbb A_f)\) given by
\[
(g_1,g_f)\longmapsto f_\infty(g_1)\,\chi(s_f(g_f))\,\phi(g_f).
\]
The proof uses conjugacy invariance of \(s_f\), the diagonal identity and
the scalar transformation law of \(f_\infty\). The orbit test and the
real slice are defined in
[HarrisKottwitzGeometricSide](../HarrisKottwitzGeometricSide.md).

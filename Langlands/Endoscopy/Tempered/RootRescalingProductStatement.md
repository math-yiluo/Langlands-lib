# Finite products of root rescalings

`Langlands.Endoscopy.Tempered.RootRescalingProductStatement` is a derived step in assembling the root-space comparison of AGIKMS, Appendix D, proof of Lemma D.3.1 (p. 187). Each symmetric orbit may use a different field of definition, so the factors can live on different additive groups.

Take a finite family of Hausdorff, second-countable, locally compact topological abelian groups \(X_i\), each admitting arbitrarily small and large compact open subgroups in the sense of `CompactOpenExhaustion`. Suppose `RootRescaling` relates \(f_i,g_i:X_i\to\mathbb C\) with integral sign \(a_i\) for every index. Then the product group also admits such subgroups and `RootRescaling` relates

\[
 x\longmapsto\prod_i f_i(x_i),\qquad x\longmapsto\prod_i g_i(x_i)
\]

with sign \(\prod_i a_i\). This includes the empty product.

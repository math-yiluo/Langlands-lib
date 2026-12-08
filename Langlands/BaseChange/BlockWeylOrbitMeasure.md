# The Weyl pushforward for a product of general linear groups

Let \(F\) be a nonarchimedean local field and \(M=\prod_i\mathrm{GL}_{n_i}(F)\)
a block Levi. For a rational maximal torus \(T_i\) in each block, take
the product of the ordinary Weyl maps
\[
  p_i\colon T_i(F)\backslash\mathrm{GL}_{n_i}(F)\times T_i(F)_{\mathrm{reg}}
    \longrightarrow \mathrm{GL}_{n_i}(F),\qquad (q,t)\longmapsto q^{-1}tq.
\]
Assume each source measure \(\rho_i\) has the local branch pushforwards
for a \(\sigma\)-finite measure \(\mu_i\) on its block. For a measurable set
\(A\subseteq M\), `BlockWeylOrbitMeasureStatement` pushes the restriction of
\(\prod_i\rho_i\) to \(p^{-1}(A)\) forward by \(p=\prod_i p_i\). It is
\(\prod_i\mu_i\) restricted to \(A\cap\operatorname{im}p\) and multiplied by
the product of the block rational Weyl orders.

The proof uses `WeylTorus.map_ordinaryOrbitMap` on each factor. The product
pushforward is the product of those measures. On measurable rectangles
the scalar and the restriction factor, and uniqueness of the finite
product measure then gives the full pushforward. Restricting the
pushforward to \(A\) is equivalent to restricting the source to \(p^{-1}(A)\).
This blockwise Weyl calculation applies to the restriction to the Levi
contracting region in Clozel, *The fundamental lemma for stable base
change*, §2.1, pp. 259–262.

# Finite detection of a Fourier germ quotient

`LieFourier.GermExpansion.toDensity` reduces the density input of `LieFourier.approximate` to finitely many distributions. It also proves finite-dimensionality of the germ space. This is a sufficient criterion motivated by the role of Howe finiteness and integrability of Fourier transforms of orbital integrals in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. I, I.4.1, pp. 74–75, as used in I.4.12, p. 100.

Let $J$ be the given surjection from cuspidal Schwartz–Bruhat tests onto $E$. Choose finitely many linear forms $L_i$ on those tests. Assume simultaneous vanishing of all $L_i$ implies vanishing of $J$. In the intended application the $L_i$ come from orbital integrals in a germ expansion. Only detection is required. On the regular elliptic open set one assumes that all supported tests are cuspidal and that for each $i$ there is an elliptic density $d_i$ with

$$L_i(\widehat f)=\int_{\mathrm{ell}} d_i(x) f(x)\,d\mu(x)$$

for all cuspidal tests $f$, with integrable product and the same Haar measure as in the Fourier transform. This formulation already incorporates the removal of the nonelliptic contribution. Neither a particular expansion nor these analytic facts are proved here.

The simultaneous kernel of the $L_i$ has finite codimension, since the corresponding quotient embeds into a finite product of copies of $\mathbb C$. It is contained in the kernel of $J$, proving finite-dimensionality of $E$. For every functional $l$ on $E$, `mem_span_of_iInf_ker_le_ker` puts $l\circ J$ in the span of the $L_i$. `densities` is a submodule by linearity of integration and stability of integrability under finite linear combinations. This gives the density formula for every $l$ and hence the regular representative in any neighborhood of zero by `LieFourier.approximate` on a zero-dimensional space.

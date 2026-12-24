# Common reference integrals for two families of proper maps

`KPTracePairedReferenceStatement` is an abstract normalization lemma for comparing the power map on a linear centre with projection on a covering centre. Fix spaces $R_i$ with levels $U_i$ and two sets of proper maps to the same targets. Locally these maps are $a_i:A_i\to R_i$ and $d_i:D_i\to R_i$ with measures $m_i,n_i$ on their domains. Globally they are $p:Z\to\prod'_i R_i$ and $q:W\to\prod'_i R_i$ with measures $\mu,\nu$.

All spaces are Hausdorff and each $R_i$ is locally compact. The measures $m_i,\mu,\nu$ are Borel, finite on compact sets and positive on nonempty open sets. The measures $n_i$ use given measurable spaces. Assume the following.

* There are points $x_i,z,w$ with $a_i(x_i)=p(z)_i=q(w)_i$.
* Cofinitely, $U_i$ is compact open and $m_i(a_i^{-1}U_i)=1$.
* Each pair of maps gives equal integrals of pullbacks of continuous real functions, locally at every index and globally on the restricted product.

Then there is one nonzero complex number $c$ for which `kpTraceProjectedReference` holds on each side. This means there are compactly supported continuous complex functions locally and globally. The local functions integrate to one and cofinitely equal the indicator of the preimage of the level. The global function integrates to $c$ and equals the product of local functions on any family of lifts of its projected coordinates.

## Proof

`normalize_reference_at` takes a nonnegative compactly supported continuous function on $R_i$ nonzero at $a_i(x_i)$. It divides by the integral of the pullback along $a_i$, which is positive by properness and positivity on open sets. On the indicated compact open levels one may use the level indicator, whose integral already equals one. Equality of projected integrals transfers the normalization to the second family.

`mk_reference` applies `kpTraceRestrictedTest.reference` to the resulting functions. This gives compactly supported global pullbacks with nonzero integral. Coercion to the complex numbers commutes with the product because the factors equal one outside a finite set at any given point. The real restricted product is continuous, so the hypothesis on the global maps gives the same integral on the two sides.

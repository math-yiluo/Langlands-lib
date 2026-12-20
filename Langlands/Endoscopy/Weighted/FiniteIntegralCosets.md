# Integral cosets over a finite unramified extension

Let \(G/F\) be affine over a nonarchimedean local field and let
\(\mathcal G\) be an integral model. For a finite separable extension
\(K/F\) of local fields with compatible valuations, put
\(U_K=\mathcal G(\mathcal O_K)\), viewed as a subgroup of \(G(K)\).
`FiniteIntegralCosets.action` is the Galois action on \(G(K)/U_K\).
The map `extend` from \(G(F)/U_F\) is injective and lands in its fixed
points.

Suppose further that the model is smooth with connected special fibre
and that \(K\) is a finite Galois subextension of the inertia fixed
field in a separable closure of \(F\). For any generator \(\sigma\)
of its Galois group, `onto` proves that every coset fixed by \(\sigma\)
comes from \(G(F)/U_F\).

## Proof

The integral closure description of \(\mathcal O_K\) identifies membership
in \(U_K\) with integrality over \(\mathcal O_F\) of the evaluations of
all model coordinates. Galois automorphisms preserve these evaluations
up to their action on scalars, so they preserve \(U_K\). The action laws
follow on representatives. The inverse image of \(U_K\) in \(G(F)\)
is \(U_F\) by `mem_integralPoints_rationalExtend_iff_valued`, giving both
well-definedness and injectivity of extension. The extended representatives
are Galois fixed.

If \(xU_K\) is fixed by the generator, it is fixed by every automorphism,
since each is a nonnegative power of the generator in this finite group.
The proof of `representatives` adapts the integral cocycle argument of
`unramifiedIntegralCosetDescent` directly to \(K\). Write
\(c_\tau=x^{-1}\tau(x)\). These values are integral and satisfy
\(c_{\tau\nu}=c_\tau\tau(c_\nu)\). By
`localUnramifiedIntegralCocycleVanishing` there exists \(f\in U_K\)
with \(c_\tau=f\tau(f)^{-1}\) for all \(\tau\). Thus \(xf\) is fixed.
Affine Galois descent gives an \(F\)-point extending to \(xf\), whose
right coset is the original one.

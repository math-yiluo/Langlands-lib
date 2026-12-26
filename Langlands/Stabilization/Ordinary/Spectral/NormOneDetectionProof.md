# Proof of detection by ordinary norm-one Hecke tests

The theorem `normOneDetection` proves `NormOneDetectionStatement` from
`Langlands.Stabilization.Ordinary.Spectral.NormOneDetection`. Let \(F\) be a number
field and \(G\) an affine group scheme over \(F\), locally of finite type and smooth
of relative dimension \(d\). Put \(A=G(\mathbb A_F)\) and let \(H\subseteq A\) be the
norm-one subgroup `normOneSubgroup F G`. Fix `TestCompacts` \(D\), with compact
subgroup \(K=D.K\) of \(G(F_\infty)\), a Haar measure \(m\) on \(H\), and an
irreducible unitary class \(\pi\) of \(H\). The theorem produces an ordinary Hecke
test \(f_0\in D.\mathrm{ordinary.space}\) whose restriction to \(H\) has nonzero
integrated operator on the irreducible model of \(\pi\).

The argument follows the mechanism described in
`Langlands/Stabilization/Ordinary/Spectral/NormOneDetection.md`: detect a nonzero
matrix coefficient near the identity with a bump function, then average on both
sides over \(K\) with weights whose translates span finite-dimensional spaces,
without losing the nonzero pairing. Only the closedness of \(H\) in \(A\) is used;
\(K\) need not lie in \(H\), and no invariance of \(m\) enters.

## The matrix coefficient and the bump

Let \(p\) be the distinguished unit vector `π.model.P.point` of the irreducible
model, and put \(c(h)=\langle p,\pi(h)p\rangle\) for \(h\in H\). It is continuous,
and \(c(1)=\|p\|^2=1\). The set \(\{h\in H:\operatorname{Re}c(h)>0\}\) is open in
\(H\), so it is \(H\cap V\) for an open \(V\subseteq A\) containing \(1\).

`exists_adelicBump` gives a real function \(\varphi\ge0\) on \(A\) with
\(\varphi(1)>0\) and \(\operatorname{tsupport}\varphi\subseteq V\), such that
\(\varphi\) (viewed as complex valued) satisfies `IsAdelicTestFunction`. Its proof
starts from the normalized kernel of `exists_normalizedAdelicTestFunction`,
supported in an identity neighborhood \(W\) with \(W W^{-1}\subseteq V\). That kernel
has integral one, so it is positive at some \(x_0\in W\), and its right translate
\(x\mapsto h(x x_0)\) is positive at \(1\) and supported in \(W x_0^{-1}\subseteq V\).
Right translation preserves the test property (`isAdelicTestFunction_comp_mul_mul`).

Write \(I(\psi)=\int_H\psi(h)c(h)\,dm(h)\) for continuous compactly supported
\(\psi\) on \(A\). Then \(I(\varphi)\ne0\): on \(H\) the integrand
\(\varphi(h)\operatorname{Re}c(h)\) is nonnegative, because \(\varphi(h)\ne0\) forces
\(h\in V\), and it is positive at \(h=1\). Since Haar measure charges nonempty open
sets, \(\operatorname{Re}I(\varphi)>0\).

## Dense finite weights on \(K\)

A weight is a continuous function \(w\) on \(K\) whose left translates
\(t\mapsto w(k^{-1}t)\) span a finite-dimensional space, that is an element of
`CompactRepresentativeWeights.finiteWeights`. `dense_finiteWeights_infinite` shows
that the weights are uniformly dense in \(C(K,\mathbb C)\). It composes a closed
linear embedding \(G\to\mathrm{GL}_N\) (`affineLinearEmbeddingStatement_viaCorepresented`)
with the complex embeddings of the archimedean completions; the resulting
representation `infiniteSubgroupRepresentation` of \(K\) is continuous and faithful,
so `CompactRepresentativeWeights.dense_finiteWeights` (Stone–Weierstrass) applies.
The construction is the one of `archimedeanMatrixRepresentation` in
`Langlands.Global.AdelicArchimedeanFiniteWeights`, applied to a subgroup of
\(G(F_\infty)\) instead of a subgroup of \(A\).

`exists_mem_finiteWeights_integral_ne_zero` turns density into a choice of weight.
Let \(\nu\) be a finite measure on \(K\) charging nonempty open sets and \(\Psi\) a
continuous function on \(K\) that does not vanish identically. Pairing
\(w\mapsto\int_K w\Psi\,d\nu\) is continuous for the uniform norm
(`continuous_integral_mul`). If it vanished on all weights it would vanish on
\(\overline\Psi\), but \(\int_K|\Psi|^2\,d\nu>0\). So some weight \(w\) has
\(\int_K w\Psi\,d\nu\ne0\).

## Averaging and Fubini

Let \(\nu\) be Haar measure on \(K\) (for its Borel structure) and write \(j(k)\) for
\(k\) viewed in \(A\). The section `NormOneIntegrals` treats integrals
\(\int_H\psi(T_k h)c(h)\,dm(h)\), where \(\psi\) is continuous with compact support
and \(T_k\) is a jointly continuous family of maps \(A\to A\) with a jointly
continuous family of left inverses \(U_k\). The points of \(H\) where some
\(\psi\circ T_k\) does not vanish lie in the compact set
\(H\cap U(K\times\operatorname{tsupport}\psi)\) (`exists_isCompact_normOne`). Hence
the integral depends continuously on \(k\) (`continuous_integral_normOne`), and
averaging over \(k\) with a continuous weight commutes with integration over \(H\)
(`integral_average_normOne`, from the compactly supported Fubini theorem
`integral_integral_swap_of_hasCompactSupport`). The families used are
\(x\mapsto x\,j(k)\) and \(x\mapsto j(k)^{-1}x\).

1. Put \(\Psi(k)=I(\varphi(\cdot\,j(k)))\). It is continuous and
   \(\Psi(1)=I(\varphi)\ne0\), so there is a weight \(b\) with
   \(\int_K b\Psi\,d\nu\ne0\).
2. Put \(r=\) `rightCompactKernelAverage ν b φ`, that is
   \(r(x)=\int_K b(k)\varphi(x\,j(k))\,d\nu(k)\), and
   \(g(k)=I(r(j(k)^{-1}\,\cdot))\). Then \(g\) is continuous, and by Fubini
   \(g(1)=I(r)=\int_K b\Psi\,d\nu\ne0\). So there is a weight \(a\) with
   \(\int_K a g\,d\nu\ne0\).
3. Put \(f_0=\) `leftCompactKernelAverage ν a r`, that is
   \(f_0(x)=\int_K a(k)r(j(k)^{-1}x)\,d\nu(k)\). By Fubini again,
   \(I(f_0)=\int_K a g\,d\nu\ne0\).

## The ordinary Hecke test

The averages \(r\) and \(f_0\) are adelic test functions
(`isAdelicTestFunction_rightCompactKernelAverage`,
`isAdelicTestFunction_leftCompactKernelAverage`). Since the weights have
finite-dimensional spans of translates, the right \(K\)-translates of \(r\), of
\(f_0\), and of \(x\mapsto f_0(x^{-1})\) span finite-dimensional spaces (the
`isInfiniteSubgroupFiniteFunction_…CompactKernelAverage…` lemmas of
`Langlands.Global.AdelicCompactKernelAverage`, with
`finiteDimensional_span_leftTranslates`). `mem_ordinary_space` shows that such a
function lies in `D.ordinary.space`. Transposing the two finite-dimensional
families (`exists_finiteDimensional_transpose`) gives one finite-dimensional space
of functions on \(K\) containing \(k\mapsto f(j(k)^{-1}x)\) and
\(k\mapsto f(x\,j(k))\) for all \(x\). The level is the intersection of the left
and right invariance subgroups of the test function with \(D.K_f\); the central
subgroup of the ordinary data is trivial, so support and equivariance are
immediate.

## Conclusion

Let \(f=D.\mathrm{restrict}(f_0)\in D.\mathrm{normOne}\). By `UnitaryModel.integrated_apply`
and `integral_inner`,

\[
 \langle p,\pi(f)p\rangle=\int_H f_0(h)\langle p,\pi(h)p\rangle\,dm(h)=I(f_0)\ne0,
\]

so \(\pi(f)\ne0\).

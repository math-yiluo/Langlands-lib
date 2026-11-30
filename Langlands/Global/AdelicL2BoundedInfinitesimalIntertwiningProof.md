# Integrating the weak Lie intertwining relation

`adelicL2BoundedInfinitesimalIntertwining` proves
`AdelicL2BoundedInfinitesimalIntertwiningStatement`.

## The statement

Let \(F\) be a number field and \(G\) a connected reductive group over \(F\),
smooth of relative dimension \(d\). Let \(K\) be a maximal compact subgroup of
\(G(\mathbb A_F)\). Let \(E=L^2([G])\) with the measure `canonicalMeasure F G`,
and let \(\pi\) be the right regular action of the archimedean points
\(H=G(F_\infty)\) on \(E\). Here \(H\) carries its Lie group structure
`smoothLieGroup F G hsmooth` with model space \(A\) = `smoothModel F d`.

Let \(V\) and \(W\) be irreducible subrepresentations of the right regular
representation of \(G(\mathbb A_F)\) on \(E\), and let \(T\) be a bounded
complex-linear operator on \(E\) with \(T(V)\subseteq W\). Call a vector
*finite* when it satisfies `IsCanonicalL2FiniteVector hG K`: its translates by
\(K\cap H\) span a finite-dimensional space and it is fixed by an open subgroup
of \(G(\mathbb A_F^\infty)\). Assume that for every \(X\in A\), every finite
\(x\in V\) and every finite \(y\in W\),
\[
\langle T(\pi(X)x),y\rangle+\langle Tx,\pi(X)y\rangle=0,
\]
where \(\pi(X)\) is `lieDerivative I π X`. Let \(\gamma:\mathbb R\to H\) be a
smooth homomorphism. The statement says that
\(T(\pi(\gamma(t))x)=\pi(\gamma(t))(Tx)\) for every \(t\) and every \(x\in V\).

Write \(X=\gamma'(0)\), the image of \(1\) under
`mfderiv 𝓘(ℝ, ℝ) I γ 0`. Since \(\gamma\) is a homomorphism,
\(\gamma(0)=1\).

## Step 1: extending the relation in the derivative topology

`DerivativeSmoothVectors I π` is the space of smooth vectors of \(\pi\) with
the topology induced by all iterated Lie derivatives. On it the value map
`derivativeCLM I π []` and the derivative map `derivativeCLM I π [X]` are
continuous linear maps to \(E\). `iteratedLieDerivative_cons` identifies the
second with \(z\mapsto\pi(X)z\). The pairing
\[
P_X(z,w)=\langle T(\pi(X)z),w\rangle+\langle Tz,\pi(X)w\rangle
\]
is therefore continuous in each variable separately, so in each variable its
zero set is closed. By the hypothesis, \(P_X\) vanishes when \(z\) is a finite
vector of \(V\) and \(w\) is a finite vector of \(W\). Taking closures first in
\(z\) and then in \(w\) shows that \(P_X(z,w)=0\) for every \(z\) in the
derivative-topology closure of the smooth finite vectors of \(V\) and every
\(w\) in that of \(W\).

## Step 2: translates of finite vectors lie in that closure

Let \(U\) be \(V\) or \(W\), let \(x\in U\) be finite and let \(g\in H\).

- `adelicL2FiniteVectorSmoothness` (the proof of
  `AdelicL2FiniteVectorSmoothnessStatement`) shows that \(x\) is a smooth
  vector of \(\pi\). By `Langlands.Archimedean.isSmoothVector_apply`, so is
  \(\pi(g)x\).
- \(\pi(g)x\) lies in \(U\) because \(U\) is invariant. Let \(L\) be an open
  subgroup of \(G(\mathbb A_F^\infty)\) fixing \(x\). Then \(L\) also fixes
  \(\pi(g)x\), because the images of \(H\) and of \(G(\mathbb A_F^\infty)\) in
  \(G(\mathbb A_F)\) commute (`AdelicGroupPoints.factors_commute`).
- `adelicL2FiniteVectorDerivativeDensity` (the proof of
  `AdelicL2FiniteVectorDerivativeDensityStatement`) applies to the closed
  invariant subspace \(U\), the compact subgroup \(K\) and the level \(L\). It
  places \(\pi(g)x\) in the derivative-topology closure of the smooth vectors
  of \(U\) that are finite and fixed by \(L\), and so in the closure of Step 1.

## Step 3: the derivative along the one-parameter subgroup

Let \(x\) be a vector such that \(\pi(\gamma(t))x\) is smooth.
`OneParameterParametrix.hasDerivAt_orbit_oneParameter`, applied at \(0\) to
the vector \(\pi(\gamma(t))x\), gives the derivative of
\(s\mapsto\pi(\gamma(s))\pi(\gamma(t))x\) at \(0\): it is
\(\pi(X)\pi(\gamma(t))x\). Since \(\gamma(s-t)\gamma(t)=\gamma(s)\), a shift by
\(t\) shows that \(s\mapsto\pi(\gamma(s))x\) has derivative
\(\pi(X)\pi(\gamma(t))x\) at \(s=t\). Here \(E\) is regarded as a real normed
space.

## Step 4: the mixed coefficient is constant

Let \(x\in V\) and \(y\in W\) be finite, and put
\(f(s)=\langle T\pi(\gamma(s))x,\pi(\gamma(s))y\rangle\). The inner product is a
bounded real-bilinear map (`isBoundedBilinearMap_inner`, with
`fderivInnerCLM_apply`). The chain rule, the continuity of \(T\) and Step 3
give
\[
f'(s)=\langle T\pi(X)\pi(\gamma(s))x,\pi(\gamma(s))y\rangle
+\langle T\pi(\gamma(s))x,\pi(X)\pi(\gamma(s))y\rangle .
\]
By Step 2 the translates \(\pi(\gamma(s))x\) and \(\pi(\gamma(s))y\) lie in the
closures of Step 1, so \(f'(s)=P_X(\pi(\gamma(s))x,\pi(\gamma(s))y)=0\). By
`is_const_of_deriv_eq_zero`, \(f(t)=f(0)=\langle Tx,y\rangle\).

## Step 5: equivariance on the whole source

Fix \(t\) and write \(g=\gamma(t)\). The set of \(v\) with
\(T\pi(g)v=\pi(g)Tv\) is closed. By `subset_closure_canonicalL2FiniteVectors`,
\(V\) lies in the norm closure of its finite vectors. So it suffices to treat a
finite \(v\in V\).

Put \(z=T\pi(g)v-\pi(g)Tv\). Then \(z\in W\), because \(T(V)\subseteq W\) and
\(V\) and \(W\) are invariant. For finite \(w\in W\), Step 4 and the unitarity
of \(\pi\) (`inner_canonicalL2RightAction`) give
\[
\langle z,\pi(g)w\rangle=\langle Tv,w\rangle-\langle Tv,w\rangle=0 .
\]
`subset_closure_canonicalL2FiniteVectors` applied to \(W\) extends this to every
\(w\in W\). Taking \(w=\pi(g)^{-1}z\in W\) gives \(\langle z,z\rangle=0\), so
\(z=0\).

The minimality condition in irreducibility enters only through
`adelicL2FiniteVectorSmoothness`. The rest of the proof uses that \(V\) and
\(W\) are closed and invariant.

## Correspondence with the source

The source is Getz–Hahn, *An Introduction to Automorphic Representations*
(`getz-hahn-2024-automorphic-representations`, SHA-256
`a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`).

- Theorem 4.4.10 (printed p. 119, PDF p. 134) states that two infinitesimally
  equivalent irreducible unitary representations of \(G(F)\), for \(F\)
  archimedean, are unitarily equivalent. The book cites Wallach for it and
  gives no proof.
- Theorem 6.6.2 (printed pp. 170–171, PDF pp. 184–185) concludes that two
  irreducible unitary representations of \(G(\mathbb A_F)\) are unitarily
  equivalent when their spaces of \(K\)-finite vectors are isomorphic as
  \((\mathfrak g,K_\infty)\times G(\mathbb A_F^\infty)\)-modules. Its proof of
  this last assertion cites Theorem 4.4.10, Proposition 5.3.8 and
  Theorem 6.6.1. The finite vectors of this file play the role of the
  \(K\)-finite vectors \(V_{\mathrm{fin}}\) of display (6.24).

The statement proved here is one analytic step towards such a comparison
inside \(L^2([G])\). A bounded operator that intertwines the two Lie algebra
actions weakly on finite vectors intertwines the actions of every smooth
one-parameter subgroup of \(G(F_\infty)\). It does not prove Theorem 4.4.10 or
Theorem 6.6.2. The cited passages of Getz–Hahn do not contain this argument;
the proof above differentiates the mixed coefficient \(f\) directly.

The Lie derivative `lieDerivative` is the manifold derivative at the identity
of the orbit map in a tangent direction. Step 3 identifies it, for
\(X=\gamma'(0)\), with the derivative along \(\gamma\). This is the analogue of
the derivative along \(\exp(tX)\) in §4.2, display (4.1) (printed p. 106, PDF
p. 121).

The October 2026 errata (`getz-hahn-2024-errata-2026-10`) make two
corrections in §6.6. The display at the top of p. 171 should read
\((\pi,V_{\mathrm{fin}})\), and the reference to Lemma 4.4.9 in the proof of
Theorem 6.6.2 should be to Theorem 4.4.9. Neither changes the assertions cited
above, and the errata contain no correction to Theorem 4.4.10.

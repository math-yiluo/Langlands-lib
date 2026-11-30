# Restricted products of group extensions

Let \(I\) be an index set and, for each \(i\in I\), let
\(1\to A_i\xrightarrow{\iota_i}E_i\xrightarrow{\pi_i}G_i\to 1\) be a group
extension `S i` and \(L_i\le E_i\) a subgroup. The restricted product
\(\prod'_i(E_i,L_i)\) is the group of families \((e_i)\) with \(e_i\in L_i\) for
all but finitely many \(i\): Mathlib's `RestrictedProduct` for the cofinite
filter, written `Πʳ i, [E i, L i]`. This module shows that it is an extension of
the restricted product of the \(G_i\) by the restricted product of the \(A_i\),
and defines the product of a family of homomorphisms on its kernel. The index
set is arbitrary; no finiteness is assumed.

No topology is used. Mathlib defines restricted products of groups and their
homomorphisms in `Mathlib.Topology.Algebra.RestrictedProduct.Basic`, which,
despite its path, contains no topology. The declarations are in the namespace
`Langlands.GroupTheory`.

## The restricted product extension

* `RestrictedKernel S L` is \(\prod'_i(A_i,\,\iota_i^{-1}(L_i))\), the
  restricted product of the \(A_i\) relative to the preimages of the \(L_i\).
* `RestrictedBase S L` is \(\prod'_i(G_i,\,\pi_i(L_i))\), the restricted product
  of the \(G_i\) relative to the images of the \(L_i\).
* `restrictedInl S L` and `restrictedRightHom S L` are the componentwise maps
  \(\prod'_i(A_i,\iota_i^{-1}(L_i))\to\prod'_i(E_i,L_i)\to\prod'_i(G_i,\pi_i(L_i))\)
  (`restrictedInl_apply`, `restrictedRightHom_apply`), built with Mathlib's
  `RestrictedProduct.mapAlongMonoidHom`.
* `restrictedProductExtension S L` is the group extension (Mathlib's
  `GroupExtension`)
  \[
  1\to\prod\nolimits'_i\bigl(A_i,\iota_i^{-1}(L_i)\bigr)\to
  \prod\nolimits'_i(E_i,L_i)\to\prod\nolimits'_i\bigl(G_i,\pi_i(L_i)\bigr)\to 1 .
  \]
* `restrictedProductExtension_central`: if every \(\iota_i(A_i)\) is central in
  \(E_i\) (hypothesis `hS`), this extension is central.

Proof of exactness. Injectivity of the first map holds componentwise. The
composite of the two maps is trivial componentwise. A family \((e_i)\) with
trivial image in every \(G_i\) is \((\iota_i(a_i))\) for some \(a_i\in A_i\),
and \(a_i\in\iota_i^{-1}(L_i)\) whenever \(e_i\in L_i\), hence for almost all
\(i\). For surjectivity, given \((g_i)\) in the restricted base, choose a
preimage \(e_i\in L_i\) of \(g_i\) whenever \(g_i\in\pi_i(L_i)\), and any
preimage otherwise; then \(e_i\in L_i\) for almost all \(i\). Centrality is
checked componentwise.

## Diagonal maps

Let \(E_0\) be a group with homomorphisms \(\varphi_i\colon E_0\to E_i\).

* `eventuallyMemSubgroup L φ` is the subgroup of the \(e\in E_0\) with
  \(\varphi_i(e)\in L_i\) for almost all \(i\) (`mem_eventuallyMemSubgroup`).
* `eventually_mem_of_closure_eq_top`: if a generating set of \(E_0\) lies in
  that subgroup, then every element does.
* `restrictedDiagonal L φ hφ` is the homomorphism
  \(E_0\to\prod'_i(E_i,L_i)\), \(e\mapsto(\varphi_i(e))_i\), defined when every
  \(e\) satisfies \(\varphi_i(e)\in L_i\) for almost all \(i\) (hypothesis `hφ`,
  `restrictedDiagonal_apply`). It is defined for any family of groups \(E_i\)
  and subgroups \(L_i\); in particular it applies to the \(G_i\) and the
  \(\pi_i(L_i)\).
* `eventually_mem_map_rightHom`: let \(p\colon E_0\to G_0\) be a surjective
  homomorphism and \(\psi_i\colon G_0\to G_i\) homomorphisms with
  \(\pi_i\circ\varphi_i=\psi_i\circ p\). Under `hφ`, for every \(g\in G_0\) one
  has \(\psi_i(g)\in\pi_i(L_i)\) for almost all \(i\), so the \(\psi_i\) have a
  diagonal homomorphism \(G_0\to\prod'_i(G_i,\pi_i(L_i))\). Proof: write
  \(g=p(e)\); then \(\psi_i(g)=\pi_i(\varphi_i(e))\in\pi_i(L_i)\) whenever
  \(\varphi_i(e)\in L_i\).

## The product map on the kernel

Let \(C\) be a commutative group and \(m_i\colon A_i\to C\) homomorphisms.
Assume that \(\iota_i^{-1}(L_i)\) is trivial for almost all \(i\), that is,
\(L_i\) meets \(\iota_i(A_i)\) trivially (hypothesis `hL`).

* `RestrictedKernel.eventually_eq_one`: every element \((a_i)\) of the
  restricted kernel has \(a_i=1\) for almost all \(i\), so the restricted
  kernel is the group of families of finite support.
* `RestrictedKernel.hasFiniteMulSupport`: the family \(m_i(a_i)\) has finite
  support.
* `restrictedKernelProd S L m hL` is the homomorphism
  \((a_i)\mapsto\prod_i m_i(a_i)\) from the restricted kernel to \(C\), a
  `finprod` (`restrictedKernelProd_apply`); it is multiplicative by
  `finprod_mul_distrib`, the two families having finite support.
* `restrictedKernelProd_mulSingle`: on the family supported at \(i\) with value
  \(a\) the product is \(m_i(a)\) (`finprod_eq_single`).

## Origin

The construction is the algebraic part of the passage from local to adelic
central extensions in Brylinski–Deligne, *Central extensions of reductive groups
by \(K_2\)*, Publ. Math. IHÉS 94 (2001), §10.4 and §10.7 (printed pp. 70–72):
there \(I\) is the set of places \(v\) of a global field, \(E_v\) is the
topological central extension of \(G(F_v)\) by the group \(\mu_v\) of
(10.3.1), for almost all \(v\) the subgroup \(L_v\) is the lift of
\(G(\mathcal O_v)\) described in §10.7 just before (10.7.3), which meets
\(\mu_v\) trivially, \(C=\mu\) is the group of roots of unity of the global
field, and the \(m_v\) are the components of the map (10.4.1). At a place \(v\)
that is not complex, \(\mu_v\) is the group of roots of unity of \(F_v\) and
\(m_v(\zeta)=\zeta^{[\mu_v:\mu]}\). At a complex place, \(\mu_v\) is trivial by
definition and \(m_v\) is the trivial homomorphism \(\mu_v=1\to\mu\).
The products \(\prod_{v\in S}\tilde G(F_v)\times\prod_{v\notin S}G(\mathcal O_v)\)
of (10.7.3), over larger and larger finite sets \(S\) of places, exhaust the
restricted product. The module `Langlands.Covering.AdelicCover` pushes the
restricted product extension out along `restrictedKernelProd`.

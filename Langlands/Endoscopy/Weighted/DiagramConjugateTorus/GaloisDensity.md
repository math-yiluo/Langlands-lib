# Galois density for the conjugate torus of an unramified diagram

This module supplies the Galois-theoretic step of the proof of
[`DiagramConjugateTorusStatement`](../DiagramConjugateTorus.md): the normalizer
condition for one Frobenius lift implies it for every element of
\(\operatorname{Gal}(F^{\rm sep}/F)\). The declarations are in the namespace
`Langlands.Endoscopy.Weighted.DiagramConjugateTorus`.

## A subgroup of the acting group

Let a group \(\Gamma\) act on a group \(X\) by group automorphisms
(`MulDistribMulAction`), and let \(U\le X\) satisfy
\(\tau x\in U\iff x\in U\) for all \(\tau\) and \(x\). Fix \(g\in X\).

- `map_conj_eq_iff`: conjugation by \(n\) maps \(U\) onto \(U\) exactly when
  \(n\) lies in the normalizer of \(U\).
- `smul_mem_normalizer`: the normalizer of such an invariant \(U\) is
  \(\Gamma\)-stable, because
  \(\tau(n)\,h\,\tau(n)^{-1}=\tau\bigl(n\,\tau^{-1}(h)\,n^{-1}\bigr)\).
- `goodSubgroup U hU g` is the set of \(\tau\) with
  \(g\,(\tau g)^{-1}\in N_X(U)\). It is a subgroup by the cocycle identities
  \(g\,((\tau\rho)g)^{-1}=g(\tau g)^{-1}\cdot\tau\bigl(g(\rho g)^{-1}\bigr)\) and
  \(g(\tau^{-1}g)^{-1}=\bigl(\tau^{-1}(g(\tau g)^{-1})\bigr)^{-1}\), together
  with `smul_mem_normalizer`.
- `mem_goodSubgroup_iff` restates membership as
  \(\operatorname{Int}(g(\tau g)^{-1})(U)=U\), and
  `mem_goodSubgroup_of_smul_eq` shows that every \(\tau\) with \(\tau g=g\) is
  a member.

## Points of group schemes

- `UnramifiedUnitLangProof.coordinates_affinePointMap`: the coordinates of a point pushed forward along
  an algebra map \(f:A\to B\) are \(f\) applied to the coordinates
  (`affinePointEvaluation_map`).
- `smul_mem_range_iff`: for a homomorphism \(f:T\to G\) over a field \(k\) and
  an extension \(L/k\), the image of \(T(L)\) in \(G(L)\) is stable under the
  coefficient action of \(\operatorname{Aut}_k(L)\) (by
  `affinePointsTarget_naturality`), and hence satisfies the invariance
  hypothesis above.

## Density

Let \(F\) be a nonarchimedean local field of characteristic zero,
\(K=F^{\rm sep}\), \(L\) the inertia fixed field `inertiaFixedField F` and
\(\sigma\) the Frobenius lift `diagramFrobenius F`.

`eq_top_of_frobenius_mem` takes a smooth affine \(G\), an \(L\)-point \(z\) of
\(G\), and a subgroup \(H\) of \(\operatorname{Gal}(K/F)\) that contains
\(\sigma\) and every \(\tau\) fixing the image of \(z\) in \(G(K)\). It concludes
\(H=\operatorname{Gal}(K/F)\). The proof:

1. `IdentityComponent.exists_finite_fixing_algHoms` gives a finite
   subextension \(E\subseteq L\) such that every element of
   \(\operatorname{Gal}(L/F)\) fixing \(E\) fixes the coordinates of \(z\).
2. Let \(\varphi\) be the arithmetic Frobenius of
   `exists_fixedField_arithmeticFrobenius`. For each \(\tau\) it gives
   \(n\in\mathbb Z\) with \((\tau|_L)^{-1}\varphi^n\) fixing \(E\). Since
   \(\sigma\) restricts to \(\varphi\) on \(L\) (`AlgEquiv.restrict_liftNormal`),
   \(\rho=\tau^{-1}\sigma^n\) restricts to this element.
3. By `GaloisPoint.coordinates_conjugate`, `UnramifiedUnitLangProof.coordinates_affinePointMap` and
   `AlgEquiv.restrictNormal_commutes`, \(\rho\) fixes the image of \(z\) in
   \(G(K)\), so \(\rho\in H\). Then \(\tau=\sigma^n\rho^{-1}\in H\).

`map_conj_eq_of_frobenius` is the consequence used later. Let \(M\) be an
integral model of \(G\) over \(\mathcal O_F\), \(t:T\to G\) a homomorphism,
\(U\) the image of \(T(K)\) in \(G(K)\), and \(g\in\) `unramifiedUnit M`. If
conjugation by \(g(\sigma g)^{-1}\) maps \(U\) onto itself, then so does
conjugation by \(g(\tau g)^{-1}\) for every \(\tau\). Write \(g\) as the image of
an unramified integral point \(y\). `eq_top_of_frobenius_mem` applies to the
\(L\)-point corresponding to \(y\) and to \(H=\)`goodSubgroup U hU g`, with
`smul_mem_range_iff` for the invariance of \(U\).

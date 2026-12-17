# The Galois root datum of the simply connected preimage torus

`ScTorusRootDatumStatement` concerns a connected reductive group $G$ over a
field $F$ with separable closure $K$, and a `Choice F G` `a`: a maximal torus
$T$ of $G$ and a simply connected cover $G_{\mathrm{sc}}$ of the derived group.
Write $U$ for `a.scTorus`, the scheme-theoretic inverse image of $T$ in
$G_{\mathrm{sc}}$, and $X_*(U_K)$ for `a.scLattice K`. The statement asserts:

- the base change of $G_{\mathrm{sc}}$ to $K$ is affine over $K$ (the instance
  `IsAffineHom` that `IsRootDatumOf` requires, given existentially);
- there are a finite index type $\iota$ and a Mathlib `RootDatum` $P$ on
  $(X^*(U_K),X_*(U_K))$ with `IsRootDatumOf` for the base change to $K$ of the
  inclusion $U\to G_{\mathrm{sc}}$;
- $P$ is reduced, and its roots have no common nonzero zero on $X_*(U_K)$;
- there is a homomorphism $\rho:\operatorname{Gal}(K/F)\to\operatorname{Aut}(P)$
  with open kernel whose coweight map at $\sigma$ is the Galois action
  `torusAction F K a.scTorus` of $\sigma^{-1}$ on $X_*(U_K)$.

## Mathematical content

$G_{\mathrm{sc}}$ is semisimple and simply connected, and $U$ is a maximal torus
of it. Over the separably closed field $K$ the torus $U_K$ splits, and
$(G_{\mathrm{sc},K},U_K)$ has a root datum; it is reduced, as the root datum of
any reductive group is, and its roots span $X^*(U_K)\otimes\mathbb Q$ because
$G_{\mathrm{sc}}$ is semisimple, which is the separation condition on
cocharacters (SGA 3, Exp. XXII; Springer, *Linear algebraic groups*, 2nd ed.,
§§7.4, 8.1). The Galois group permutes the roots of $U_K$, so its action on
cocharacters is the coweight part of an action on the root datum; it is
continuous because $U$ splits over a finite separable extension. The inverse
in the coweight map matches the convention of `IsRootDatumOf.galoisRootDatumAut`.

This file states the assertion and does not prove it.

# The first obstruction for a regular elliptic element

`FirstObstructionStatement` is the regular torus case of Kottwitz, *Stable trace formula: elliptic singular terms* (1986), §§6.1–6.3, pp. 381–382, expressed before the duality isomorphism of (2.1.1), pp. 373–374.

## Data

A `RegularDatum` specifies the geometric isomorphism $\psi:G_0\to G$ over $\bar F$ as a natural family `LocalGroupIso`, a rational section $\gamma_0$ of $G_0$, a maximal torus $T_0$ with the choices for the algebraic fundamental group, and a morphism $d:D\to G$. In this module $D$ denotes the **derived subgroup** when `IsRegularElliptic` holds. The hypothesis makes both derived groups simply connected, so $D$ itself plays the role of $G_{\mathrm{sc}}$ in §6.2. It also requires $G_0$ quasi-split and $G$ connected reductive. For each $\sigma$ there must be a geometric point $h_\sigma\in D(\bar F)$ with

$$\sigma(\psi(x))=d(h_\sigma)\psi(\sigma x)d(h_\sigma)^{-1}$$

on geometric points. This expresses inner twisting in derived group coordinates. The full scheme-theoretic centralizer of $\gamma_0$ must be represented by the indicated maximal torus, and `IsEllipticTorus` imposes ellipticity. Thus the element lies in its centralizer torus and is strongly regular semisimple.

## Cocycle

Put $B=\bar F\otimes_F\mathbb A_F$ and let $T_1$ denote the preimage of $T_0$ in the simply connected cover. For $\gamma\in G(\mathbb A_F)$ geometrically adelically conjugate to $\psi(\gamma_0)$, `HasFirstClass` uses the chart of §6.2 with $i=\psi|_{T_0}$. It takes $g\in D(B)$ such that $d(g)\gamma d(g)^{-1}=\psi(\gamma_0)$. Write $j:T_1(B)\to G(B)$ for `transport`. For each $\sigma$ the cocycle value is the coset of $t_\sigma$ in $T_1(B)/T_1(\bar F)$, with

$$j(t_\sigma)=d\big(g\,\sigma(g)^{-1}h_\sigma\big).$$

Indeed, after applying $\sigma$ one restores the embedding by left multiplication by $h_\sigma^{-1}$. The right action of $t_\sigma$ in §6.2 multiplies $d(g)$ on the left by $j(t_\sigma)^{-1}$. Equating the two points gives the displayed order of factors. The equation is imposed on representatives of a locally constant cocycle. The geometric conjugacy test uses `AdelicFibre` with the opposite order of the tensor factors, related by the symmetry of the tensor product.

The proposition asserts existence and uniqueness of the resulting cohomology class and identifies its triviality with meeting $G(F)$ under conjugation by $D(\mathbb A_F)$. For a torus $T_1$, the quotient by its geometric centre in §6.2 is exactly the quotient above. The simply connected Hasse principle used in this descent is `Langlands.GroupScheme.NumberFieldHassePrincipleStatement`, proved by `Langlands.GroupScheme.numberFieldHassePrinciple`. Its scope includes type $E_8$, so the historical exclusion in §6.1 is unnecessary here.

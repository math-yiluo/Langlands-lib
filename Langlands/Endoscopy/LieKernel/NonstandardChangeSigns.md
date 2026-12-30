# Norm signs over symmetric orbits under an equivariant bijection

The module `Langlands.Endoscopy.LieKernel.NonstandardChangeSigns` concerns the product
appearing in `WeilRootChangeStatement`:
$$
\prod_{[\alpha]\ \text{symmetric}}
\begin{cases}1&f(\alpha)\text{ is a norm from }F_\alpha\text{ to }F_{\pm\alpha},\\-1&\text{otherwise,}\end{cases}
$$
over the Galois orbits of a finite root set $R$ that contain their negatives. Each orbit is
represented by `Quotient.out`, and the norm condition is `TransferFactor.IsRootNorm`.

## Invariance

- `isRootNorm_galois`, `isRootNorm_galois_iff`: $f$ is a norm at $\alpha$ if and only if
  $\sigma f$ is a norm at $\sigma\alpha$. Given $f=y\,\tau(y)$ with $y$ fixed by the
  stabilizer of $\alpha$ and $\tau\alpha=-\alpha$, use $\sigma(y)$ and $\sigma\tau\sigma^{-1}$.
- `isSymmetric_galois`: symmetry of an orbit does not depend on the representative.
- `isRootNorm_congr`: the norm condition depends only on the stabilizers of $\alpha$ and
  of $\{\alpha,-\alpha\}$.
- `out_mem`, `mem_orbits`, `out_rel`: elementary facts on `TransferFactor.orbits` and its
  representatives.

## The product formula

`prod_sign_eq`. Let $R$ and $R'$ be Galois-stable finite root sets, with $R'$ stable under
negation. Let $\varphi:R'\to R$ be a bijection commuting with the Galois actions and with
negation. Let $f$ be a family of units with $f(\sigma\alpha)=\sigma f(\alpha)$ on $R$,
and let $f'=f\circ\varphi$ on $R'$. Then the two products of norm signs over symmetric
orbits are equal.

Equivariance shows that $\varphi$ preserves the stabilizers of each root and of its pair.
The norm conditions at $\beta$ and at $\varphi(\beta)$ therefore agree, and so does
symmetry. The map $[\beta]\mapsto[\varphi(\beta)]$ is a bijection of the filtered orbit
sets, with inverse induced by $\varphi^{-1}$. Since the chosen representative of
$[\varphi(\beta)]$ is a Galois conjugate of $\varphi(\beta)$, Galois invariance of the sign
identifies the factors (`Finset.prod_bij'`).

On a symmetric orbit the norm sign is the quadratic character of
$F_{\pm\alpha}^{\times}$ attached to $F_\alpha/F_{\pm\alpha}$, as in
Langlands–Shelstad, *On the definition of transfer factors* (1987), §2.5 (iii).
For the ratio $a'_\alpha/a_\alpha$ of two sets of $a$-data (§2.2), Lemma 3.2.C
explains why the character value is independent of the orbit representative.
J.-L. Waldspurger, *Le lemme fondamental implique le transfert* (1997), §3.2,
pp. 164–165, uses these characters on ratios of root values in the change of Weil index.

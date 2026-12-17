# Arithmetic Frobenius and the local torus class

Let $F$ be a nonarchimedean local field, $K=F^{\mathrm{sep}}$,
$\Gamma=\mathrm{Gal}(K/F)$, $I$ the inertia subgroup and $U=K^I$.
Write $Y=X_*(T_K)$ for an $F$-torus $T$. We compare two descriptions
of a class in $H^1(F,T)$.

* In `LocalDuality.IsTorusClassMap`, the map $d$ to $(Y_\Gamma)_{\rm tors}$
  is characterized by evaluating every fixed dual character using the
  exponential cup and the local invariant.
* `Geometry.Building.Kottwitz.torusKottwitz` maps $T(U)$ to $Y_I$.
  It is characterized by the norm square over finite Galois splitting
  extensions of $U$. The additive order of a uniformizer in the splitting
  field is $+1$.

Take a locally constant cocycle $z:\Gamma\to T(K)$. Given $b\in T(K)$
such that $z(i)=b\,i(b)^{-1}$ on inertia, put

$$
 z_b(g)=b^{-1}z(g)g(b).
$$

`HasUnramifiedValue F T hT σ z b a x` says that $a\in T(U)$ has
image $z_b(\sigma)$ in $T(K)$ and that the image of $x\in Y$ in
$Y_I$ is $\kappa_T(a)$. This relation uses actual extension of
coefficients and the inertia projection for the Kottwitz map.

`ArithmeticTorusClassStatement` asserts that such a trivialization on
inertia exists for every cocycle. For **every** trivialization and every
lift $\sigma$ of the residue cardinality power map, it asserts existence
of $a,x$ as above and the equality

$$
 [x]_\Gamma=d([z])
$$

in full coinvariants for all such choices and all cup-normalized $d$.
The right side is viewed in the full group by the torsion inclusion.
The statement uses the actual absolute residue homomorphism. A topological
generator chosen without reference to the residue power would leave the
normalization undetermined. No unramified splitting hypothesis on $T$
is imposed. Existence and uniqueness of $d$ are separate parts of
`LocalDuality.TorusDualityStatement`.

## Origin and scope

Waldspurger uses evaluation at arithmetic Frobenius followed by passage
to coinvariants. The comparison here isolates the compatibility of that
operation on a torus with the cup convention, using the norm definition
of its valuation. The expected positive sign comes from the carry
cocycle of a uniformizer for an unramified cyclic extension of degree
$n$. Its local invariant is $1/n$ modulo one. In the norm-zero cochain
of `Langlands.Tate`, for $n>1$ only the inverse generator contributes
at the arithmetic generator, giving the uniformizer tensored with the
chosen lattice vector. The statement asks for the comparison also when
the splitting extension is ramified. This module gives no proof of it.

* Waldspurger E, `waldspurger-endoscopie-changement-caracteristique-preprint`, §§1.2–1.3 pp. 6–7 and §1.8 pp. 12–14 especially Lemma 1.8.2, SHA-256 `17e707c396eeab61417f72e2b936ec7ab91a572c03284937c11a558c759d695b`.
* Kaletha and Prasad, `kaletha-prasad-2023-bruhat-tits-new-approach`, §11.1 Proposition 11.1.1 p. 421, SHA-256 `05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.

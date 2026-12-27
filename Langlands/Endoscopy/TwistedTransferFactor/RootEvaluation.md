# Evaluation of twisted root norms on the torus

`RootEvaluationStatement` asserts that the sum of absolute roots over a restriction fibre is fixed under precomposition by the twist, is Galois equivariant in the restricted character and changes sign under negation. Its value on a torus point depends only on the class modulo the image of $1-\theta$. Negation inverts the value, and evaluation on a Galois invariant class is Galois equivariant.

Take a [splitting frame](RestrictedGauge.md) $X$ over a separable closure $K/F$. Write $T$ for its torus, $S$ for the fixed subgroup of $\theta$, and $\rho$ for the action on $X^*(S_K)$. At $t\in T_K(K)$, represented in `TorusPoints`, `normValue` evaluates the character [rootSum](FoldedNorm.md) by `Lie.characterValue`. Thus for every $x\in X^*(S_K)$ it gives

$$
 z_t(x)=\prod_{\alpha|_{S_K}=x}\alpha(t)\in K^\times.
$$

The product is over the absolute roots of the frame and is one on empty fibres. For a restricted root this is the evaluation of the orbit norm by [RestrictionFibresStatement](RestrictionFibres.md).

`TwistEquivalent` asks for $u\in T_K(K)$ satisfying $t\theta(u)=t'u$. `RationalModuloTwist` asks for this relation between $t$ and $\sigma^{-1}t$ for every $\sigma\in\operatorname{Gal}(K/F)$. Using inverse conjugation here gives the same condition as using conjugation. The resulting formula is

$$
 z_t(\rho(\sigma)x)=\sigma(z_t(x)).
$$

In particular a root stabilizer fixes the value. This isolates the norm argument used for the choice of lift and Galois representative in Kottwitz–Shelstad §4.3. The statement assumes the rationality condition on the class when deriving this formula. It does not assert the existence of a diagram or of rational lifts.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §1.3 pp. 15–16 on the norm and §4.3 pp. 35–37, especially the argument on p. 36 using (3.3.4).

# Rational classes in a Levi orbit

`Langlands.Endoscopy.Weighted.LeviRationalClassesStatement` states the
bijection of §5.4 (4) in a form for group actions. It concerns a stable
orbit with a rational base point.

Let $L/k$ be any Galois extension and $M$ a connected reductive group
scheme over $k$. Let $\chi$ be a $k$-cocharacter of $M$ and let
$R=Z_M(\chi)$. The subgroup `leviPoints L χ` of $M(L)$ evaluates the
centralizer functor at $\operatorname{Spec} L$. The action
`leviGaloisAction` on this subgroup restricts the coefficient action by
naturality. Write $\Gamma=\operatorname{Gal}(L/k)$.

Suppose $X$ carries compatible left actions of $M(L)$ and $\Gamma$,
so $\sigma(gx)=\sigma(g)\sigma(x)$. Fix $x\in X^\Gamma$ and assume
$\operatorname{Stab}_{M(L)}(x)\subseteq R(L)$. Then `leviClassMap L χ x`
is bijective. With the [stable orbit convention](../StableOrbit.md), the
map is induced by inclusion on representatives and has the form

$$
 R(L)^\Gamma\backslash (R(L)x)^\Gamma
 \longrightarrow M(L)^\Gamma\backslash (M(L)x)^\Gamma,\qquad [z]\mapsto[z].
$$

The fixed groups act through their inclusions, so the image of a pair of
Levi-conjugate rational points is ambient-conjugate by the same element.
No finiteness or topology on $X$ is required.

## Relation to the descent formula

The source is J.-L. Waldspurger, *À propos du lemme fondamental pondéré
tordu*, `waldspurger-2009-twisted-weighted-fl`, SHA-256
`dd496bd6ad951eae5585496abe3d46ecff353f4ba1888c4400ac5ad39cc9a647`,
§5.4 pp. 153–154, (3)–(4). The statement isolates the orbit argument by
replacing the regularity used there by its stabilizer consequence.
For the application take $L$ an algebraic closure of the characteristic-zero
local field, $M$ the connected Levi centralizer at the prime-to-$p$ part,
$R$ its smaller rational Levi and $X$ the ambient Lie space with adjoint
action. The base point is a rational representative of the smaller
matching stable class. The equality $M_x=R_x$ in the source supplies the
stabilizer condition. Constructing this representative, realizing $R$ as
a cocharacter centralizer and verifying the stabilizer condition for the
matching parameter are separate from this statement.

One way to see why the assertion extends to this setting is to consider
$g\in M(L)$ with $gx$ rational. Then $g^{-1}\sigma(g)\in R(L)$, so the
coset of $g$ in $M/P(\chi)$ is rational. A rational lift of that coset
reduces the transporter to an element of $P(\chi)(L)$. Applying the Levi
projection to this element gives the same cocycle and hence a point in
the Levi orbit in the required rational class. Injectivity uses the
stabilizer condition directly. This file defines the map and states the
bijection.

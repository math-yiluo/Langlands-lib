# Extension of a root-preserving inclusion of tori

`Langlands.Group.MatrixTorusExtension.ExtensionStatement` concerns connected complex reductive matrix groups of arbitrary sizes. It states an extension property with control of conjugation.

## Matrix and torus data

For a finite free abelian group $Y$, let $T(Y)=\operatorname{Hom}(Y,\mathbb C^\times)$, written `Dual Y` with `Dual` from `Langlands.Endoscopy.Weighted.LatticeExponential`. Take a subgroup $H\leq\mathrm{GL}_n(\mathbb C)$ and a homomorphism $j:T(Y)\to\mathrm{GL}_n(\mathbb C)$. `IsChart H j` requires all of the following.

* $H$ contains every invertible matrix satisfying all polynomial equations in the entries that hold on $H$ (`StandardModel.Algebraic`). It is connected in the usual topology. Every normal subgroup of $H$ whose elements $g$ have $g-1$ nilpotent is trivial.
* $j$ is injective, lands in $H$, and has image equal to its centralizer in $H$.
* There are a matrix $p\in\mathrm{GL}_n(\mathbb C)$ and weights $a_i\in Y$ such that $p j(z)p^{-1}=\operatorname{diag}(z(a_i))$ for every $z$.

Use the same conditions for $H_1,j_1,Y_1,n_1$. In both groups use `DiagonalTorusLie.IsCurveRoot`. A root is a nonzero $y$ admitting an injective group homomorphism $u$ from the additive complex line into the group, polynomial in each matrix entry, satisfying $j(z)u(r)j(z)^{-1}=u(z(y)r)$ for every $z,r$.

## Extension property

Let $f:Y_1\to Y$ be a surjective integral linear map inducing a bijection from the roots of $H_1$ to those of $H$. Put $k(z)=j_1(z\circ f)$. Two ambient matrices $g,g_1$ are `Compatible j j₁ f` if for each $z$ a single $z'$ satisfies both
$$
gj(z)g^{-1}=j(z'),\qquad g_1k(z)g_1^{-1}=k(z').
$$
Assume each $w_1\in H_1$ normalizing the full image of $j_1$ has some compatible $w\in H$.

The conclusion gives a group homomorphism $i:H\to\mathrm{GL}_{n_1}(\mathbb C)$ with three properties.

1. It is a closed embedding for the usual topology, has image in $H_1$, and satisfies $i(j(z))=k(z)$.
2. Every element of $H_1$ equals $c i(h)$ with $c\in H_1$ centralizing all of $H_1$ and $h\in H$.
3. Suppose $g,g_1$ are compatible and each normalizes both its group and its full torus. Then some $t\in H$ satisfies $g_1 i(h) g_1^{-1}=i(t h' t^{-1})$ whenever $h,h'\in H$ and $g h g^{-1}=h'$. The same $t$ works for all $h$.

## Mathematical origin

This is a derived matrix formulation of the extension problem for a reductive subgroup generating a group together with its centre. The hypotheses specialize the matrix conditions of `Elliptic.DualModel` and `Elliptic.IsDualEmbedding` to just the group and one torus. The polynomial test agrees with `MatrixLGroup.Algebraic`, and `IsCurveRoot` specializes to `Elliptic.IsDualRoot`. The normalizer condition is designed to detect compatibility with coroots through the reflections on characters, as in the finite-order reflection argument of `Elliptic.DualRealization.exists_rootPairingEquiv_of_coroot_weyl`. The inner ambiguity in the last clause expresses the rigidity of conjugations once the torus action is fixed. The statement includes tori and equal-rank groups and assumes no choice of a pinning or a group scheme realization.

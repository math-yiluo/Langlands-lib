# Proof of the continuous homomorphic lift of an outer action

`outerActionLift` proves `OuterActionLiftStatement` (module `Langlands.Stabilization.Elliptic.OuterActionLift`). Take a Zariski-closed subgroup $H\subseteq\mathrm{GL}_n(\mathbb C)$, connected in the classical topology and with no nontrivial normal subgroup of unipotent matrices. Let $W$ be a topological group and $E$ a subgroup of $\mathrm{GL}_n(\mathbb C)\times W$ projecting onto $W$ with fibre $H$ over $1$. Suppose that the elements of $E$ over some open subgroup $U$ of $W$ act on $H$ by inner automorphisms. Then there is a continuous homomorphism $c\colon W\to\mathrm{GL}_n(\mathbb C)$ whose values normalize $H$, such that each $x\in E$ acts on $H$ as conjugation by $c(x_2)h$ for some $h\in H$.

The proof follows the argument recorded in the Markdown of the statement. Its third step, the multiplicative choice of matrices implementing pinned automorphisms, is `exists_implementedAut_section` in `Langlands.Stabilization.Elliptic.QuasiSplitRealization.PinnedSplitting`.

## Auxiliary results

* `QuasiSplitRealization.exists_matrixGroup_of_algebraic`: such an $H$ is the image on complex points of a closed embedding `ρ : MatrixRepresentation G (Fin n)` of a connected reductive complex group scheme `G`. Apply `exists_matrixGroup` to the matrix L-group over the trivial group with group $H\times\{1\}$, whose dual group (`MatrixLGroup.dual`) is $H$.
* `QuasiSplitRealization.exists_normalizerOuterAction`: fix a split pinning `p` of `G` and let $N$ be the normalizer of $\rho(G(\mathbb C))$ in $\mathrm{GL}_n(\mathbb C)$. There is a homomorphism $f\colon N\to$ `p.basedRootDatumAut` with two properties.
  1. $f(x)=1$ whenever $x$ acts on $\rho(G(\mathbb C))$ by conjugation like an element of $\rho(G(\mathbb C))$.
  2. For every $x\in N$, the pinned lift of $f(x)$ is implemented by $\rho(g)x$ for some $g\in G(\mathbb C)$.

  By `exists_lift_conj`, each $x\in N$ implements a scheme automorphism $\alpha(x)$ of `G`. It is unique by `implements_unique`, so $\alpha$ is a homomorphism. Let $\pi$ be the projection to based automorphisms from `pinnedAutomorphismGroup`, for an adjoint quotient from `adjointQuotientExistence`. Its kernel is the group of inner automorphisms of `G` by adjoint points, and $\pi$ composed with the pinned lift is the identity. Set $f=\pi\circ\alpha$.
  * Property 1: if $x$ acts like $\rho(g)$, then $\rho(g)$ implements $\alpha(x)$. By `implements_inner` and uniqueness, $\alpha(x)$ is conjugation by $g$. That lies in the kernel of $\pi$ by `SplitPinning.innerAction_basePointIso_lift`.
  * Property 2: the pinned lift of $\pi(\alpha(x))$ times $\alpha(x)^{-1}$ lies in the kernel of $\pi$. Lift its adjoint point to a complex point $g$ of `G` (`IsAdjointQuotient.exists_basePoint_lift`). Then the pinned lift is conjugation by $g$ composed with $\alpha(x)$, which $\rho(g)x$ implements (`implements_mul`).

  This refines `exists_normalizerAction` of `QuasiSplitRealization.OuterAction` by adding property 1, which follows from the description of $\ker\pi$. In property 2 the retraction identity ensures that the pinned lift and $\alpha(x)$ have the same image under $\pi$.

## Proof of `outerActionLift`

1. Realize $H=\rho(G(\mathbb C))$ with `exists_matrixGroup_of_algebraic`. `G` is smooth, hence reduced, and locally of finite type. `ρ` is semisimple: `reductiveCharZeroSemisimplicityStatement` gives semisimplicity of the representation on complex points, and `isSemisimpleStable_iff_rationalRepresentation` converts it to `ρ.IsSemisimple`. Choose a split maximal torus (`exists_isMaximalTorus_isSplitTorus_of_isSepClosed`) and a pinning `p` (`splitPinningExistence`). Take $f$ from `exists_normalizerOuterAction` and a homomorphic section $s$ of the implemented based automorphisms from `exists_implementedAut_section`.
2. For $x\in E$, the first coordinate $x_1$ normalizes $H$: $x(y,1)x^{-1}=(x_1yx_1^{-1},1)$, and the fibre of $E$ over $1$ is $H$. This gives a homomorphism $F\colon E\to$ `p.basedRootDatumAut`, $x\mapsto f(x_1)$. Two elements of $E$ over the same $w$ differ by an element of $H\times\{1\}$, which $F$ kills by property 1. So $F$ factors through the projection $E\to W$, which is onto. Choosing $(g_w,w)\in E$ for each $w$, the map $a(w)=F(g_w,w)$ is a homomorphism $W\to$ `p.basedRootDatumAut` with $a(x_2)=F(x)$ for all $x\in E$.
3. By property 2, every $a(w)$ lies in `implementedAut ρ p`. Let $c=s\circ a$, a homomorphism $W\to\mathrm{GL}_n(\mathbb C)$. Each $c(w)$ implements the pinned lift of $a(w)$.
4. Continuity: for $w\in U$, the hypothesis on $U$ and property 1 give $a(w)=1$, so $c(w)=1$. Since $U$ is an open neighbourhood of $1$, $c$ is continuous at $1$ (`ContinuousAt.congr`), hence continuous (`continuous_of_continuousAt_one`).
5. Normalization: $c(w)\rho(y)c(w)^{-1}=\rho(\sigma(y))$ for the automorphism $\sigma$ that $c(w)$ implements, so $c(w)$ normalizes $H=\rho(G(\mathbb C))$.
6. The action of $E$: let $x\in E$ and $w=x_2$. Property 2 gives $g\in G(\mathbb C)$ such that $r x_1$ implements the pinned lift of $f(x_1)=a(w)$, where $r=\rho(g)$. The matrix $c(w)$ implements the same automorphism. Hence $r x_1\,y\,(r x_1)^{-1}=c(w)\,y\,c(w)^{-1}$ for $y\in H$, so $x_1yx_1^{-1}=(c(w)h)\,y\,(c(w)h)^{-1}$ with $h=c(w)^{-1}r^{-1}c(w)$. This $h$ lies in $H$ because $c(w)^{-1}=c(w^{-1})$ normalizes $H$.

# Fixed torus points in the twisted splitting formula

`SplittingPathStatement` constructs the point of the torus in the splitting formula from a pinned normalizer decomposition. The Weyl label, the canonical representative, the inversion product and the resulting torus point are all fixed under their respective twists. The formula in the ambient group uniquely characterizes the point.

## Data

Let $K/F$ be a field extension, $G/F$ affine and locally of finite type, and $i:T\to G$ a maximal torus. Use an $F$-automorphism $\alpha$ of $G$ inducing $\theta$ on $T$. A `TwistedPinning` uses a rational splitting with pinned torus $\bar T$, a canonical section $n$ satisfying the simple Tits condition on its pinned generators, and a [Tits action](TitsAction.md) for $\alpha$ on $G_K(K)$.

Use $a$-data on the roots of $T$. A `SplittingFrame` supplies an $\alpha$-fixed $h\in G(K)$ and an isomorphism $e:\bar T_K\to T_K$ given on points by conjugation by $h$. Its [root action](SplittingAction.md) preserves positivity and the $a$-data, and conjugates each Weyl permutation to the permutation of the corresponding image under the Tits action.

## Point formula

For two such frames $X,Y$ for the same data and $\sigma\in\mathrm{Aut}(K/F)$, a `SplittingPath` is a decomposition
$$
h_X^{-1}\sigma(h_Y)=n(w)t,\qquad t\in\bar T(K).
$$
Use the identifications between $K$-points and rational points after base change. Let $x$ denote the transported product in $T(K)$ of coroots with their $a$-values over positive $j$ for which $w^{-1}j$ is not positive. Define
$$
z=x\,e_X\big(n(w)t^{-1}n(w)^{-1}\big).
$$
Then $z$ is fixed by $\theta$ and it is the unique point of $T(K)$ satisfying
$$
i(z)=i(x)h_X n(w)\sigma(h_Y)^{-1}.
$$
The statement requires the displayed decomposition. It treats the pointwise step, without asserting the cocycle law. Allowing two different frames puts a change of positive roots at $\sigma=1$ in the same form as the diagonal calculation $X=Y$.

## Sources

- `kottwitz-shelstad-1201-5658-v1-pdf`, SHA-256 `eaa0a8ab1e182e0297dd9b4e46c296fa370060a5f0c2d90136b4d925700a0904`, §§2.1–2.2 pp. 3–5, formulas (2.1.3)–(2.1.5), Lemma 2.2.2 and Proposition 2.2.3.

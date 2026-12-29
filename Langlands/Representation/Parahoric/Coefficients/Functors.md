# Ordered parahoric image functors over a field

Let $G$ be profinite of invertible pro-order over the field $k$. Use
`Langlands.Parahoric.Coefficients.S k G` as in `Coefficients.Average`.
The groups $G,L$ have the same universe. A `Parahoric.Pair ι` consists
of two subgroups $U,V$ normalized by the image of a homomorphism
$\iota:L\to G$, together with continuity of $\iota$. The functors below
need only these data and `hG : Compact.InvertibleProOrder k G`. In
particular the definitions require neither a product decomposition nor a
basis of normal subgroups compatible with $U,L,V$.

Write $P=e_U$, $Q=e_V$. The normalizer identities make $PQ$ an
$L$-endomorphism `op` on the pullback of each smooth $G$-representation
$N$. Naturality of the averages packages these maps as `ordered`.
`res D hG` takes its image. The surjection `project D hG N` sends $x$ to
$PQx$, so restriction is precisely $P(N^V)\subseteq N^U$ (`res_image`,
`res_fixed`). The notation `project` refers to the map onto the range.
There is no assumption that $PQ$ is idempotent. `res_map_val` identifies
the action on morphisms with restriction of the given linear map.

For a smooth $L$-representation $M$, `functions ι` takes the smooth part
of coinduction. Its vectors are functions with $f(\iota(l)g)=l f(g)$ and
an open stabilizer for right translation $R(g)f(t)=f(tg)$. The coefficient
map `coeff` sends $x$ to $g\mapsto a(gx)$ for an $L$-map $a$ on the
pullback. Applied to evaluation at $1$ after $PQ$ on functions it gives
the natural endomorphism `standard`. Thus

$$
  (Tf)(g)=(PQ R(g) f)(1),\qquad I(M)=\operatorname{im} T.
$$

This is `ind D hG`. Its elements are invariant on the left by $V$
(`ind_leftV`), and `ind_map_apply` gives postcomposition on their values.
Both image functors use `imFunctor`, whose morphisms are induced by
naturality. `project_natural` and `standard_natural` give vector formulas,
the latter computing $T(bx)(g)=b(PQgx)(1)$ for an equivariant map $b$
into functions. When $U,V$ are finite, `project_finite` and
`standard_finite` take normalized sums over $(u,v)$ of $u(vx)$ and
$f(uvg)$ respectively. This fixes the order of both averages.

The models follow `Langlands.Representation.Parahoric.Functors` and
Crisp–Meir–Onn, *A variant of Harish-Chandra functors*, Definition 2.7,
its following discussion and (2.9), p. 8 (`crisp-meir-onn-1607-04486-v1`,
SHA256 `4de74d03cd00c4820952da07639e97b5d0e21ed7149022e0b69ed482ea7307ac`).
Compare Dat, *Finitude pour les représentations lisses de groupes p-adiques*,
§2.5 and Corollaire 2.6, pp. 6–7 (`dat-math-0607405-v1`, SHA256
`038dcd95dabd0c83a9e1ccd32e179e1f037a65dddbedf652a36cd5e803b6c49b`).
The field generalization uses `Coefficients.Average` for the two normalized
operators and the smooth part of Mathlib's coinduction for the function
model. It requires no topology on the field and no splitting hypothesis.

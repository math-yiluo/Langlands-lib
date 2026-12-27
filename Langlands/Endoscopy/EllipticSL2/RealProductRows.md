# Joint interpolation on products of real norm-one tori

Take finitely many real nonsquares $d_i$ and form $P=\prod_i T_{d_i}$, where $T_{d_i}$ is the real norm-one torus of the quadratic algebra with parameter $d_i$. A tuple $g$ of torus tests gives the pure tensor value $e_g(y)=\prod_i g_i(y_i)$, denoted by `ev`. Let $S\subseteq P$ be any set of sample tuples. For a finite family of distinct points $z_j\in P$ and coefficients $c_j\in\mathbb C$, `distribution` evaluates to $\sum_j c_j e_g(z_j)$.

`evaluation_iff` proves that for every finite collection of such tests there is one finitely supported linear combination of evaluations on $S$ recovering the distribution on all tests in the collection if and only if

$$\forall j,\qquad c_j\ne 0\ \Longrightarrow\ z_j\in\overline S.$$

The closure is taken in the product topology. In particular the theorem allows restrictions coupling the sampled coordinates.

## Proof and pairing with source rows

The real and imaginary coordinates embed each compact torus into the plane. The proof of `bump` restricts a smooth cutoff on the plane to get a test equal to one at a given point and zero outside any prescribed neighbourhood. A basic product neighbourhood and multiplication give `product_bump`. If $z_j$ lies outside the closure, take the neighbourhood avoiding both $\overline S$ and the other finitely many points. The resulting pure tensor vanishes on every sample and has distribution value $c_j$, forcing $c_j=0$.

Conversely, at each point of the closure, continuity of the product gives a limit of evaluation rows along the filter induced from neighbourhoods of the point. `Interpolates.of_tendsto` in `ArchCentralInterpolation` turns this into exact interpolation on finite test sets. The sum and scalar rules from `ArchCentralProductInterpolation` assemble the distribution.

For any source test space $X$ with rows $R(f,r)=e_{T(f)}(r)$ on $S$, `paired_iff` characterizes interpolation on the disjoint union of source and target tests. In addition to the closure condition, the prescribed source value must satisfy $D(f)=\sum_j c_j e_{T(f)}(z_j)$ for every $f$. Necessity follows by using the indistinguishable rows of $f$ and $T(f)$. Sufficiency follows by precomposing target interpolation with the map that takes $f$ to $T(f)$ and keeps target tests fixed. This is the finite-product version of the transfer argument in `RealConeInterpolation`.

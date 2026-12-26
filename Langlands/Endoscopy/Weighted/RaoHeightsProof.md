# Proof of the Iwasawa height and height gallery statements

`Langlands.Endoscopy.Weighted.Unramified.raoHeights` proves
[`RaoHeightsStatement`](RaoHeights.md). It is the pair of
`RaoHeights.iwasawaWeight`, which proves `IwasawaWeightStatement`, and
`RaoHeights.iwasawaGallery`, which proves `IwasawaGalleryStatement`. The
second is `RaoHeights.iwasawaGallery_of_chamberPath`, a proof of the gallery
statement from `ChamberPathStatement`, applied to `RaoChambers.chamberPath`
of [RaoChambersProof](RaoChambersProof.md). The notation is that of the
statement page and of the Euclidean root model of
[GMFamilies](../../LinearAlgebra/GMFamilies.md). Write $h_U(g)$ for
`h g U`, and $\iota$, $K$, $U_D$ for the Levi embedding, the compact
subgroup and the radical of the parabolic chart.

## Invariance of the modified weight

Fix $g$ and put $H'_U=\operatorname{modified}(h(g),α,t)_U
=h_U(g)-\sum_i (t_i/2)\,\operatorname{res}_a(\pm α_i)$. Since $-h(g)$ is a
positive orthogonal set (`IwasawaHeights.positive`), the family clause of
`ChamberWeight.rootHull` shows that the exponentials of $H'$ form a
$(G,M)$-family. `ChamberWeight.rayFormula` gives a regular parameter
$Λ$, fixed once for all $g$, and computes the weight of a family from
any decomposition $H_U=z+G_U$ on the chambers as `ray Φ a Λ G`.

Suppose that $h_U(g')=z+h_U(g)$ on every chamber $U$, for some $z\in a$.
The shift in `modified` does not depend on the heights, so
$\operatorname{modified}(h(g'))_U=z+\operatorname{modified}(h(g))_U$.
The ray formula, applied to the family for $g'$ with this decomposition
and to the family for $g$ with $z=0$, gives the same value
`ray Φ a Λ (modified a (h g) α t)` for both weights. Thus the two weights
agree. The field `IwasawaHeights.left` gives such a $z$ for left translation
by $\iota(m)$. The field `IwasawaHeights.right` gives $z=0$ for right
translation by an element of $K$.

## The gallery along a chamber path

`ChamberPathStatement`, applied to the reference chamber $P$
(`IwasawaHeights.valid`) and the target $T$, gives a path
$P=U_0,U_1,\ldots,U_m=T$. `RaoHeights.pathGallery` is the height gallery
of length $m$ with

$$
 v_i(g)=\exp\bigl(-μ(h_{U_i}(g))/s\bigr).
$$

These functions are positive, and continuous because each $h_U$ is
continuous on chambers and $μ$ is a linear form on a finite-dimensional
space. For the multiplier of the stabilizer, take $x\in H$. The
isomorphism $e:A\simeq H$ of `ParabolicMeasures` is surjective and satisfies
`he`, so $x=\iota(m)$ with $m=e^{-1}(x)$. Then `IwasawaHeights.left` gives
$z$ with $v_i(xg)=\exp(-μ(z)/s)\,v_i(g)$ for all $i$ and $g$.

`RaoHeights.pathGallery_adapted` shows that a parabolic motion is adapted
at $i$ if its chart has the reference Levi embedding and compact subgroup
and $h_{U_i}$ vanishes on its radical. Then $v_i(n)=\exp(0)=1$ on that
radical. For $m\in M$, $n$ in the radical and $k$ in the compact subgroup,
the two translation laws give
$h_{U_j}(\iota(m)nk)=z+h_{U_j}(n)$, hence the common multiplier
$\exp(-μ(z)/s)$. At $i=0$ the reference motion $Q$ itself is adapted, by
`IwasawaHeights.zero` and $U_0=P$.

For a step $i<m$, the pair $U_i,U_{i+1}$ is adjacent along the wall of the
path, its leaving roots lie in $P\setminus T$ and its entering roots in
$T\setminus P$. `AdjacentHeights` therefore supplies a label $r_i$, an
order $d_i$ and a motion $N_i$. They are chosen for all $i$ at once. The
step identity `HeightGallery.step` for $N_i$ consists of:

* adaptedness at $i$, from `pathGallery_adapted` with the equalities of
  Levi embeddings and compact subgroups and the vanishing of $h_{U_i}$ on
  the radical of $N_i$;
* the local finiteness of $N_i$;
* the character $b\mapsto ψ_{r_i}(b)$ tends to one along the generic
  positions and is eventually different from one. The proof
  `RaoHeights.eval_tendsto_one` uses that the finite product of integral
  powers of the coordinates is continuous on the torus, with value one at
  the unit. The second assertion holds at every generic position by the
  hypothesis on the $ψ_j$;
* the chart identity, which is `ParabolicMotion.WallRatio` of $N_i$ for
  $f=v_{i+1}$, since $v_{i+1}(g)=\exp(-μ(h_{U_{i+1}}(g))/s)$.

The equalities of ambient quotient measures and of moving points come
directly from `AdjacentHeights`.

## Orders and the terminal value

Put $x_k=c_k\operatorname{res}_a(α_k)$ and, for a label $j$ and a chamber
index $i\le m$,

$$
 f_j(i)=μ\Bigl(\sum_{q(k)=j,\ α_k\in U_i}x_k\Bigr).
$$

Then $f_j(0)=0$ because no listed root lies in $P$, and $f_j(m)=o_j$ by
the hypothesis on the target orders. No listed root leaves along the path,
since a leaving root lies in $P\setminus T$. Hence a listed root positive
on $U_i$ is positive on $U_{i+1}$. A listed root entering at step $i$ has
label $r_i$. Comparing the summands one by one gives

$$
 f_j(i+1)-f_j(i)=\begin{cases} d_i & r_i=j,\\ 0 & r_i\neq j,\end{cases}
$$

using the formula for $d_i$ from `AdjacentHeights`.
`RaoHeights.fin_telescope` is the telescoping identity
$f(m)-f(0)=\sum_{i<m}\bigl(f(i+1)-f(i)\bigr)$ on `Fin (m + 1)`. It gives
$o_j=\sum_{r_i=j}d_i$ in the reals, hence in the natural numbers. For
$m=0$ both sides are zero.

Finally $U_m=T$ and
$v_m(g)^s=\exp(-μ(h_T(g))/s)^s=\exp(-μ(h_T(g)))$ by `Real.exp_mul`, since
$s\neq0$.

# Almost every point of a regular centralizer is regular with the same torus

The module `Langlands.Endoscopy.LieKernel.RegularCartanConull` (namespace
`Langlands.Endoscopy.LieKernel.RegularCartan`) proves the following for a regular point
$x$ of the Lie algebra $\mathfrak g(F)$ of a connected reductive group $G$ over a field
$F$ of characteristic zero (`Regular G x`). Off finitely many proper subspaces of its Lie
centralizer $\mathfrak c=\ker\operatorname{ad}x$ (`Cartan G x`), every point is regular,
with the same rational torus and the same Lie centralizer. Over a nonarchimedean local
field these exceptional subspaces are null for every Haar measure on $\mathfrak c$. It
also shows that the rational torus of $x$ fixes $\mathfrak c$ pointwise.

Notation is as in `Langlands.Endoscopy.LieKernel.RegularCartan`: $t\colon S\to G$ is a
rational maximal torus, $K$ a separable closure of $F$, `pinning K hG t ht` the Galois
pinning datum with torus $S$, $p$ its split pinning, and $\alpha_i$ its roots.

## Statements

* `exists_rootVector K hG t ht i`: the weight space of $t_K$ for the root $\alpha_i$
  contains a nonzero vector.
* `scalarExtension_bracket K hG t ht v hw`: if $w$ lies in the $\alpha_i$-weight space,
  then the scalar extension of $dt(v)$ to $\mathfrak g(K)$
  (`Lie.schemeScalarExtension`, applied to `1 ⊗ₜ dt v`) acts on $w$ by
  $[dt(v)_K,w]=d\alpha_i(v_K)\,w$.
* `exists_bad hG x hx`: there is a finite set $s$ of $F$-subspaces of $\mathfrak c$ such
  that no $W\in s$ contains $x$, and every $w\in\mathfrak c$ outside all $W\in s$
  satisfies `Regular G w`, `torus G w = torus G x` and `Cartan G w = Cartan G x`.
* `cartan_ae hG x hx dV hdV`: if $F$ is a nonarchimedean local field, then for every
  additive Haar measure $dV$ on $\mathfrak c$, almost every $v$ is regular with
  `torus G v = torus G x`.
* `lie_eq_zero_of_mem`, `mem_of_lie_eq_zero`: $w\in\mathfrak c$ if and only if
  $[x,w]=0$.
* `smul_cartan hx hs v`: every $s$ in the rational torus `torus G x` (the stabilizer of
  $x$ in $G(F)$) fixes every $v\in\mathfrak c$.
* `torus_eq_of_regular hx v hv`: if $v\in\mathfrak c$ is regular, then
  `torus G v = torus G x`.

## Proofs

`exists_rootVector`: $\alpha_i$ is a root of $t_K$ (`isRootDatum`), and roots have
nonzero weight spaces. `scalarExtension_bracket` combines `PinnedOrbit.toral_bracket`
with `toralVector_pinning` and `Lie.schemeScalarExtension_one_tmul`.

`exists_bad`. Write $x$ regular with torus $t$, so the centralizer of $x$ is represented
by $t$. By `mem_range_iff_lie_eq_zero`, $\mathfrak c$ is the image of $dt$. Choose
nonzero root vectors $e_i$ (`exists_rootVector`) and let

$$W_i=\{w\in\mathfrak c : [w_K,e_i]=0\},$$

an $F$-subspace of $\mathfrak c$, since scalar extension is linear. Take $s=\{W_i\}$,
which is finite. Write $x=dt(v_x)$. The centralizer of $x$ is represented by $t$, so
$v_x$ satisfies the root condition (`rootValue_ne_zero`). Then
`scalarExtension_bracket` gives $[x_K,e_i]=d\alpha_i(v_{x,K})e_i\neq0$, so
$x\notin W_i$. Now let $w\in\mathfrak c$ avoid every $W_i$ and write $w=dt(v_w)$. If
$d\alpha_i(v_{w,K})=0$, then `scalarExtension_bracket` would put $w$ in $W_i$. So $v_w$
satisfies the root condition. Then `centralizer_eq` shows that the centralizer of $w$
is represented by $t$, and `lieDiscriminant_ne_zero` that its Lie discriminant is
nonzero; so $w$ is regular. Both rational tori are the $F$-points of the centralizer
(`RationalLie.stabilizer_eq_elementCentralizer`), and both centralizers equal the range
of $t$, so the tori agree. By `mem_range_iff_lie_eq_zero` for $w$, both Lie centralizers
are the image of $dt$.

`cartan_ae`. Choose continuous linear coordinates on $\mathfrak c$
(`RegularNull.nonempty_coordinates`). Each $W\in s$ is proper because it misses $x$, so
it is null (`RegularNull.measure_submodule_eq_zero`). The finite union is null, and off
it `exists_bad` applies.

`smul_cartan`. Write $v=dt(u)$ using `mem_range_iff_lie_eq_zero`. The point $s$ lies in
the $F$-points of the centralizer of $x$ (`stabilizer_eq_elementCentralizer`), which is
the range of $t$. The range of $t$ centralizes $dt(u)$
(`Lie.range_le_elementCentralizer_target`), so $s$ lies in the stabilizer of $v$.

`torus_eq_of_regular`. Since $[v,x]=-[x,v]=0$, the point $x$ lies in the Lie centralizer
of $v$. By `smul_cartan` for $v$, the torus of $v$ fixes $x$. By `smul_cartan` for $x$,
the torus of $x$ fixes $v$. Each torus is a stabilizer, so each is contained in the
other.

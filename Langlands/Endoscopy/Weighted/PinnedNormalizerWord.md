# Words of pinned simple lifts acting on the split torus

Let `p` be a split pinning of an affine group scheme `G` over a field `k`, and
let `r : KostantRootMaps p c` be root maps with integral coefficients `c`. The
simple lift of a simple root `a` is
$n_a=x_a(1)\,x_{-a}(-1)\,x_a(1)$ (`KostantRootMaps.simpleLift`). For a list
$L=(a_1,\dots,a_r)$ write $n_L=n_{a_1}\cdots n_{a_r}$
(`(L.map r.simpleLift).prod`) and $s_L$ for `simpleWord p L`. The module
`Langlands.Endoscopy.Weighted.PinnedNormalizerWord` shows that $n_L$
normalizes the split torus and acts on characters, weight spaces and toral
vectors through $s_L$. Its declarations lie in the namespace
`Langlands.Endoscopy.Weighted.PinnedWord`.

## The simple lift as a Weyl point

`simpleLift_eq`: if $2\neq0$ in `k`, then $n_a$ is the constant point of
`weylPoint (r.pos a) (r.neg a)`. The proof is group theory in the points over
the algebra `k`. The private lemma `gauss` is the rank-one relation of `r` in
the form
$$
  x_a(x)\,x_{-a}(y)=x_{-a}(v^{-1}y)\,a^\vee(v)\,x_a(v^{-1}x)\qquad(v=1+xy).
$$
From this, the private lemma `braid` derives the braid identity
$x_a(1)x_{-a}(-1)x_a(1)=x_{-a}(-1)x_a(1)x_{-a}(-1)$ at $v=2$. This identity
matches the definition of the Weyl point.

## Characters and weight spaces

* `ofIdx_smul` writes the action of the simple reflection on characters as
  precomposition with the lattice reflection isomorphism.
* `simple_mem` and `word_mem`: if $|W|$ is invertible in `k` (so that
  $2\neq0$, `PinnedOrbit.two_ne_zero`), then $\operatorname{Ad}(n_a)$ maps the
  $\chi$-weight space into the $s_a\chi$-weight space. This uses
  `KostantTransition.normalizes`. It follows that $\operatorname{Ad}(n_L)$ maps
  the $\chi$-weight space into the $s_L\chi$-weight space (induction on `L`,
  with `simpleWord_cons`).
* `characterValue_reflection`: reflecting a character and the torus point at
  which it is evaluated leaves the value unchanged.
* `word_conj`: $n_L t n_L^{-1}$ is again a torus point $t'$, with
  $(s_L\chi)(t')=\chi(t)$ for every character $\chi$.
* `word_toral`: $\operatorname{Ad}(n_L)$ carries the toral vector of $\xi$ to
  the toral vector of some $\xi'$, with
  $d(s_L\chi)(\xi')=d\chi(\xi)$. Both statements are proved by induction on
  `L`, through the reflection isomorphism of the torus induced by $n_a$.
* `weightEquiv_simpleWord`: a based automorphism `e` of the root datum
  satisfies $e(s_L\chi)=s_{e(L)}\,e(\chi)$, where $e(L)$ permutes the
  letters.
* `eq_of_mem_weightSpace`: a nonzero vector lies in at most one weight space,
  because the weight spaces of a split torus form an internal direct sum.

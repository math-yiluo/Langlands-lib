# Inflation and the ordered averaging images

Work in `Langlands.Parahoric.Coefficients` over a field `k`. Let `D` and
`D'` be pairs for `ι : L →* G` and `ι' : L' →* H` and let `F : D.Hom D'`.
Thus `q : G →* H` and `qL : L →* L'` are continuous, the square with the
Levi maps commutes, and `q` maps each of the two averaging groups onto its
counterpart. Assume `G` and `H` profinite with invertible pro-order in `k`.
For a surjection `q` the second pro-order condition follows from the first
by `Compact.InvertibleProOrder.of_surjective`.

* `resInfl` identifies pullback along `q` followed by restriction for `D`
  with restriction for `D'` followed by pullback along `qL`. The comparisons
  preserve the underlying vector. By `avg_pull`, averaging over a subgroup
  acts on the pullback as averaging over its image. Applying this first to
  `V`, then to `U`, identifies the two images and gives `resInfl_project`
  on the original smooth module. The operator is $e_U e_V$.
* For `indInfl` assume additionally that `q` is onto and that `D.IsProduct`
  and `D'.IsProduct` hold. In each pair both averaging subgroups must be
  closed and the multiplication map must be bijective. Pullback along
  `qL` followed by induction for `D`
  is naturally isomorphic to induction for `D'` followed by pullback along
  `q`. In the smooth coinduced model the inverse sends $f$ to $f\circ q$.
  The forward map sends a function $y$ in the image to the function taking
  $q(g)$ to $y(g)$ (`indInfl_apply`, `indInfl_inv_apply`). On the original
  coinduced spaces `standard_inflFun` intertwines the two standard operators
  and `indInfl_onto` gives the resulting square on their images.
  In the other direction `deflFun` first averages an arbitrary input
  function over the kernel and then descends it. Its value at $q(g)$
  is the average of $y(gk)$ over the kernel (`deflFun_evaluation`). The
  resulting map commutes with coefficient maps (`deflFun_natural`) and
  with the surjections onto the two images (`indInfl_onto_deflFun`).

For induction the key issue is surjectivity of composition with `q` on the
standard images. First average a representative over $K=\ker q$. This does
not change its standard image (`standard_avg`). Indeed the average over
$K$ commutes with translations and the average over $V$. Factor each
$k\in K$ as $u\,ι(l)\,v$ by `Pair.Hom.kernel_factors`. The two outside
factors disappear against $e_U$ and $e_V$, and $l$ normalizes $U$ and acts
trivially on the pulled-back coefficients. The resulting $K$-fixed
representative descends. Surjectivity of `qL` follows from uniqueness of
product coordinates and ensures the equivariance of the descended function.
Its open stabilizing subgroup is obtained by mapping one upstairs along the
open surjection `q` (`exists_inflFun`). This also works for infinite `H`.
Naturality follows from postcomposition on the coefficients.

For compatible open normal subgroups these are the two inflation squares
of Crisp–Meir–Onn, *A variant of Harish-Chandra functors*,
`crisp-meir-onn-1607-04486-v1`, Theorem 2.15(5), p. 10, proof p. 12.
That source uses complex coefficients and virtual decompositions. The
argument here uses genuine products for induction and allows nonsplitting
fields of invertible pro-order. Compare the inflation square in Dat,
*Finitude pour les représentations lisses des groupes p-adiques*,
`dat-math-0607405-v1`, proof of Corollaire 2.6, p. 7, in the setting of
Proposition 2.2 with a pro-$p$ subgroup and $p$ invertible. The passage
to general surjections here uses the open mapping theorem in Mathlib.

# Multiplication from simple squares and ascents

This is the signed permutation calculation for the normalizer words in
the reduction of Mœglin–Waldspurger I.6.3(13). It gives a version of
the Tits multiplication law that allows an external action on the
group of representatives. The intended labels are coroots at $-1$.

Write $D_t(h,k)$ for the product of the labels $t_i$ on the positive
indices which change sign twice under successive inverse images by
$h$ and $k$. The labels belong to a commutative group with a map $j$
into the group of representatives. For a normalized section $n$,
assume that $n_h h(-)n_h^{-1}$ permutes the images of the labels
according to the unsigned permutation of $h$. Assume generation as a
monoid by steps of the following kinds.

* A sign preserving step has the ordinary twisted product law on its
  right multiplication.
* A simple step $k$ is an involution with one inversion $i$ and
  $n_k k(n_k)=j(t_i)$. Right multiplication by it has the ordinary
  law when $h$ takes $i$ to a positive root.

`Section.product` proves
$$
 n_h h(n_k) = j(D_t(h,k)) n_{hk}.
$$
For a simple step the unique inverted index is fixed as an unsigned
index. In the descent case $hk$ has an ascent at the same step, so the
product reduces to the transported square. For a triple $h,k,l$,
`defect_assoc` reindexes the middle product by the permutation of $h$
and compares the eight sign patterns. This identity and transport of
the labels make the set of right arguments satisfying the formula for
every left argument a submonoid. It contains the generating steps.
The proof of transport on products takes place before applying the
torus map, so the ambient group can be noncommutative.

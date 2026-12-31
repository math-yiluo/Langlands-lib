# A pointwise test for matching simple representatives

`SimpleRootComparison` compares a simple root of a split pinning over $K$
with a simple root of a split pinning equipped with `KostantRootMaps` over
$k$. Given a field isomorphism $\varphi:K\to k$ and a group homomorphism
$f$ on rational points, the test requires that

* the normalized positive point at one maps to the positive point of the
  given root maps at one and has nonidentity image,
* the negative root subgroup maps into the corresponding negative root
  subgroup on rational points, and
* the coroot points correspond under $\varphi$.

In characteristic zero, `SimpleRootComparison.map_tits` identifies the image
of the pinned Tits representative with `KostantRootMaps.wordPoint` at the
matched root. The test is intended for projection from a simply connected
cover, so no injectivity of $f$ on the whole group is assumed.

## Uniqueness of the opposite triple

Fix a root $\alpha$ over $k$ and a nonidentity point $x$ in its root
subgroup. Let $n=l x r$ be a normalizing triple with $l,r$ in the opposite
root subgroup. The linked rank-one parametrization expresses $n$ as the
product of a coroot point and the rank-one representative at one.
Thus $n$ inverts all coroot points $h(t)=\alpha^\vee(t)$ by the rank-one
relation. It also exchanges the two root subgroups.

`eq_of_inverts` shows that any other triple $y x z$ with opposite factors
which inverts all $h(t)$ equals $n$. Write it as $v n w$ with $v=y l^{-1}$
and $w=r^{-1}z$. The factors $v,w$ are unique since conjugation by $n^{-1}$
takes the first into the positive subgroup and multiplication of points of
opposite root subgroups is injective. Multiplication on both sides by
$h(t)$ fixes the triple and replaces $v,w$ by their conjugates by $h(t)$
and $h(t^{-1})$, respectively. Hence both factors are fixed by the coroot.
At $t=2$ this scales the negative root coordinate by $1/4$, so the fixed
coordinate vanishes in characteristic zero.

For `map_tits`, the source Tits point has an opposite triple by construction.
Its image inverts all target coroot points by the field isomorphism. On the
target side the rank-one relation rewrites the positive-negative-positive
word as a negative-positive-negative triple. This word normalizes the torus
by `wordPoint_normalizes`. The positive middle points agree by hypothesis,
so uniqueness gives the result.

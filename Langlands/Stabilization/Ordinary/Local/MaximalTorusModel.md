# A global maximal torus with compatible local embeddings

Let $E/F$ be a Galois extension of number fields. Fix a finite place $v$
of $F$ with a unique prolongation $w$ to $E$, recorded as a
`FullCompletion` $P$. Let $G$ be a connected reductive group over $F$ and
$j:T\to G_{F_v}$ a maximal torus split over $E_w$.

`MaximalTorusModelStatement` asserts the existence of a maximal torus
$i:S\to G$ over $F$ and an $F_v$-isomorphism $a:S_{F_v}\to T$ such that
$\operatorname{Int}(g)\circ i_{F_v}=j\circ a$ for some $g\in G(F_v)$.
The same $S$ works for every $n\ge 0$. For each $n$ one can choose number
fields $K/F$ and $L=KE$ with the following properties.

* $L/K$ is Galois of degree $[E:F]$, and restriction gives an isomorphism
  $\operatorname{Gal}(L/K)\simeq\operatorname{Gal}(E/F)$. The torus
  $S_K$ is maximal in $G_K$ and $S_L$ is split.
* There are $n+1$ pairs $(t,z)$ of places of $K,L$ with distinct $t$,
  each $z$ the unique place above $t$. Each pair is a copy of $P$ in the
  sense of `FullCompletion.IsCopy`. The completion maps $F_v\to K_t$
  and $E_w\to L_z$ are isomorphisms.
* `TorusConjugateAt` holds at every such $t$. Write
  $e:G_{K_t}\simeq (G_{F_v})_{K_t}$ for the canonical comparison of direct
  and iterated scalar extension. There are an isomorphism
  $a_t:S_{K_t}\to T_{K_t}$ and a $K_t$-point $g_t$ of $(G_{F_v})_{K_t}$
  such that
  $$
  \operatorname{Int}(g_t)\circ e\circ i_{K_t}=j_{K_t}\circ a_t.
  $$
* For each two pairs, the upper completions admit a field isomorphism
  preserving the images of $E$. It fits into a square with an isomorphism
  of the lower completions over the rational $p$-adic field and respects
  the decomposition maps to $\operatorname{Gal}(L/K)$, as specified in
  `FullCompletion.Compatible`.

This combines the approximation and splitting steps in Arthur,
*A stable trace formula III*, §7, proof of Lemma 7.2, pp. 99–100, around
(7.5). For the application $G$ plays the role of the global quasisplit
Levi. Approximation first gives $S$. Its local isomorphism with $T$
allows the splitting construction to be applied to $S$, and scalar
extension transports the conjugacy equation to each copy. The statement
concerns the embeddings of maximal tori and leaves the construction of
the inner twist and the ambient group separate.

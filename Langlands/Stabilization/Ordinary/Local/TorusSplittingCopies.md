# Compatible full places for a global torus splitting model

Let $E/F$ be a finite Galois extension of number fields with a finite place
$v$ of $F$ admitting a unique prolongation $w$ to $E$. Let $T$ be an
$F$-torus split by $E_w$. For each natural number $n$,
`TorusSplittingCopiesStatement` asserts the existence of a number field
$K/F$ and a compositum $L=KE$ over $F$ with the following properties.

* $L/K$ is Galois of degree $[E:F]$, and restriction gives an isomorphism
  $\operatorname{Gal}(L/K)\simeq\operatorname{Gal}(E/F)$. The torus $T_L$
  is split.
* There are $n+1$ distinct finite places $v_i$ of $K$ over $v$, each
  with a unique prolongation $w_i$ to $L$ lying over $w$. Each pair is a
  `FullCompletion.IsCopy` of the original pair, so the natural maps on both
  completed fields are bijective.
* For every $i,j$ there exists a comparison $L_{w_i}\simeq L_{w_j}$ that
  identifies the two images of every element of $E$. It satisfies
  `FullCompletion.Compatible`, so it covers an isomorphism of base
  completions over the rational $p$-adic field, and conjugation of local
  automorphisms respects their images in $\operatorname{Gal}(L/K)$.

This combines the two changes of field in Arthur, *A stable trace formula
III*, §7, proof of Lemma 7.2, pp. 99–100. First split $T$ while preserving
the local extension. Then use split base change at the distinguished place
to obtain as many copies as desired. Compositum generation and the degree
identity give the asserted restriction isomorphism. The extra index allows
one place to be kept outside any choice of $n$ of the copies, as in (v).
The statement treats the fields and splitting of a given global torus.
It does not assert the existence of the inner twists in (7.4).

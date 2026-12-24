# Corrected representatives in the splitting cocycle

Let $K/F$ be a field extension, $G$ an affine group scheme over $F$ with
`GaloisPinningData` $d$, and $p$ its split pinning over $K$. In the namespace
`Langlands.Endoscopy.TransferFactor.Splitting`, `factor d n A w` is the image
under `basePoints` of `corrected p n A w` from `SplittingProduct`. Thus for
pinned root coefficients $A_j\in K^\times$ and a choice $n$ of normalizer points
indexed by the Weyl group, its formula in $G(K)$ is
$$
m(A,w)=\left(\prod_{j>0,\,w^{-1}j<0}\alpha_j^\vee(A_j)\right)n(w).
$$
This is the factor between $h$ and $\sigma(h)^{-1}$ in the splitting cocycle
of Langlands and Shelstad, *On the definition of transfer factors* (1987),
§2.3, formula (2.3). The lemmas here prepare the comparison in Lemma 2.3.A.

* `factor_mul` transfers `corrected_mul` to these points. For a canonical Tits
  section, $n(u)$ acting by $u$ on characters, $A_{-j}=-A_j$ and $B_j=A_{uj}$,
  it gives $m(A,u)m(B,v)=m(A,uv)$.
* For $G$ locally of finite type and a rational splitting, `smul_factor` gives
  $\sigma(m(A,u))=m(B,v)$ if $v=\sigma u\sigma^{-1}$ in the pinned action,
  $\sigma(n(u))=n(v)$ and $B_{\sigma j}=\sigma(A_j)$. Reindexing by the pinned
  action preserves the positivity conditions. Each term transforms by
  `smul_eval` and equivariance of the coroots.
* Suppose also that $K$ is infinite and that $e$ identifies the pinned torus
  with a maximal torus $T$ over $K$ by conjugation by $h$. Write $\beta_j$ for
  the transported root. If $h^{-1}\sigma(h)=n(w)t$ for a pinned torus point $t$
  and $n(w)$ acts by $w$, then `root_transport` gives
  $\sigma(\beta_k)=\beta_{w\sigma k}$. Hence $\sigma^{-1}(\beta_j)$ has unique
  index $\sigma^{-1}w^{-1}j$, by injectivity of the transported roots.
  `inverse_negative` reduces the universal condition of `splittingTorusPart`
  to $w^{-1}j<0$. `torusPart_eq` identifies the terms of the resulting products
  by functoriality of cocharacter evaluation. Finally, `cocycle_eq` conjugates
  the torus factor back through $h$, obtaining $h m(A,w)\sigma(h)^{-1}$ for
  $A_j=a(\beta_j)$, for any function $a$ on the geometric characters of $T$.

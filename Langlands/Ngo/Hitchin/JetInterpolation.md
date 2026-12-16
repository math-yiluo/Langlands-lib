# Simultaneous interpolation of jets of sections in large degree

Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111
(2010), proof of Proposition 5.7.2, printed p. 103 (source
`ngo-2010-fundamental-lemma-published`), uses that for $\deg D$ large the linear
map from the space of sections $\mathcal A$ of $\mathfrak c_D$ to
$\prod_i\mathfrak c(\bar{\mathcal O}_{x_i}/\epsilon^{N_i}\bar{\mathcal O}_{x_i})$
is surjective, for distinct points $x_i$ of $\bar X$. This file states that
input, and a flat form of it on the scheme of sections, for a family
$c=(c_D)_D$ of schemes over the curve indexed by line bundles, and states it for
linear families. It contains definitions only: the statements are not proved
here.

The degree of a line bundle $D$ is `Scheme.Modules.degree k D.obj`, that is
$\chi(D)-\chi(\mathcal O_X)$, computed for the structure morphism of $X$ over $k$.
The notation of `Langlands.Ngo.Hitchin.Jet` is used throughout.

## Statements for a family

- `JetInterpolation X c`: for all bounds $r$ and $L$ there is an integer $d_0$
  such that for every line bundle $D$ with $\deg D\ge d_0$, every algebraically
  closed field $K$ with $t:\operatorname{Spec}K\to\operatorname{Spec}k$, every
  family of $n\le r$ formal discs `δ i` of $X_K$ with pairwise distinct centres
  `(δ i).point`, every $N\le L$, every type $J$ with trivializations `τ i` of
  $c_D$ over the discs, and every $w:\{0,\dots,n-1\}\times J\times\{0,\dots,N-1\}\to K$,
  some section $s$ of $c_D$ over $X_K$ has
  `jetTuple (RingHom.id K) spec_id_comp δ τ s = w`.
- `FlatJetEvaluation X c`: with the same uniformity in $D$, $K$, the discs, $N$
  and the trivializations, and for every scheme $A$ over $k$ with an isomorphism
  `e` from the functor it represents to the functor of sections `base X (c D)`,
  there is a flat morphism
  $\varepsilon:A_K\to\operatorname{Spec}K[y_{i,j,m}]$ such that for every field
  homomorphism $\varphi:K\to\Omega$ and every $\Omega$-point $b$ of $A$ over
  $\operatorname{Spec}\varphi\circ t$, the composite of the induced
  $\Omega$-point of $A_K$ with $\varepsilon$ is the $\Omega$-point with coordinates
  `jetTuple φ rfl δ τ (pointSection e b hb)`.

Compared with the source, a single jet length $N\le L$ is used at all points,
every line bundle of large degree is allowed, and the trivializations over the
discs are arbitrary. Since an automorphism of affine space over $K[[z]]$ induces a
bijection on jets of each length, the choice of trivialization does not affect
surjectivity.

## Linear families

`IsLinearCoefficientFamily X c` asks for finitely many module sheaves $F_i$ on $X$,
locally free of constant ranks $r_i$ (`IsLocallyFreeOfRank`), and weights
$e_i>0$, with a `LinearStructure` on each $c_D$ identifying its points with
families of sections of $F_i\otimes D^{\otimes e_i}$ (`tensorObj`, `tensorPow`).
For a split group and the Chevalley base with invariants of degrees $e_i$, this
holds with all $F_i=\mathcal O_X$.

- `LinearJetInterpolationStatement` and `LinearFlatJetEvaluationStatement` assert
  `JetInterpolation X c` and `FlatJetEvaluation X c` for every linear family on a
  curve $X$ over a field $k$ that is smooth of relative dimension one, proper and
  geometrically connected.

The expected proof is the vanishing of
$H^1\bigl(X_K,F_{i,K}\otimes D_K^{\otimes e_i}(-N\textstyle\sum_l x_l)\bigr)$ for
$\deg D$ large, uniformly in $K$ and in at most $r$ points $x_l$, followed by the
identification of the jets of sections at the discs with sections of the
quotient by the ideal $\prod_l\mathfrak m_{x_l}^N$.

## Discs and trivializations exist

- `SmoothCurveFormalDiscStatement`: if $X$ is smooth of relative dimension one
  over $k$, every $K$-point $x$ of $X$ over $t$ is the centre of a formal disc
  `δ : FormalDisc X t`. This is the identification of the completed local ring of
  $X_K$ at a rational point with $K[[z]]$.
- `LinearDiscTrivializationStatement`: if the points of $C$ over $X$ are the
  families of sections of module sheaves $E_i$ locally free of constant ranks
  $r_i$, then $C$ has a trivialization over every formal disc with coordinates
  $\Sigma_i\{0,\dots,r_i-1\}$, since each $E_i$ becomes free over $K[[z]]$.

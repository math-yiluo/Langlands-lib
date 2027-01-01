# A split global torus model for local marked twists

Let $P=(v,w)$ be a finite place of a Galois extension $E/F$ of number
fields with $w$ the unique place above $v$. Write $V=F_v$. Take an adjoint
quotient $q:G\to A$ over $F$ and a maximal torus $j:T\to G_V$ split by
$E_w$. The input torus need only be given over $V$.

`MarkedTorusModelStatement` gives a maximal torus $i:S\to G$ over $F$,
an isomorphism $a:S_V\to T$ and $g\in G(V)$ with
$\operatorname{Int}(g)\circ i_V=j\circ a$. There are number fields
$K/F$ and $L=KE$ with $L/K$ Galois of degree $[E:F]$, and a full copy
$Q$ of $P$ for $L/K$ in the sense of `FullCompletion.IsCopy`. Thus the
maps on both completions are bijective. Over $K$ the map $q_K$ remains
an adjoint quotient and $i_K$ remains maximal, with $S_K$ split by $L$.
If $G$ is quasisplit then $G_K$ is quasisplit.

These choices work for every `MarkedLocalTwist` $X$ of $q_V,j$ with
connected reductive group $J_X$. Write $W$ for the lower completion at
$Q$. The statement gives a marked twist $Y$ of the new reference data
$q_K,i_K$ completed over $W$, with connected reductive group $J_Y$.
`MatchesMarkedTorusModel` gives the precise comparison. Let $c_D$ be
`copiedGroupIso` from the pullback of an $F$-group $D$ via $V$ to its
pullback via $K$. Put
$$t=a_W\circ c_S^{-1},\qquad u=c_G\circ\operatorname{Int}(g)_W^{-1}.$$
There are a $V$-embedding $\bar V\to\bar W$ and a $W$-isomorphism
$f:(J_X)_W\to J_Y$. With $k$ denoting the marking and $l$ the geometric
chart of a twist, they satisfy
$$f\circ(k_X)_W\circ t=k_Y,\qquad
  l_Y\circ f_{\bar W}=u_{\bar W}\circ\operatorname{extend}(l_X).$$
Here `extendTwistChart` uses the chosen embedding. If the cocycle of $X$
is identically one, the cocycle of $Y$ is identically one.

This is a derived step in Arthur, *A stable trace formula III*, §7,
proof of Lemma 7.2, p. 99 and (7.5). `MaximalTorusModelStatement` gives
the approximation and splitting extension. The inverse conjugation in
$u$ puts the local chart in the coordinates of that model. Naturality
of the quotient and the tower comparison allows application of
`MarkedTwistTransportStatement`. This formulation chooses the torus in
the ambient reference group before realizing a Levi via a cocharacter.
It presupposes the global reference group and the local marking, and
makes no assertion of simultaneous realization of twists at several places.

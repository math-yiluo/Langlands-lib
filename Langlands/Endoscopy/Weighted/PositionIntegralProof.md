# Integration over finitely many parahoric positions

`Langlands.Endoscopy.Weighted.positionIntegral` proves
[`PositionIntegralStatement`](PositionIntegral.md). Let $j : H \to G$ be a
closed embedding, $K \subseteq G$ a compact open subgroup, $S = j(T)$ with
$T \subseteq H$ closed, and $dS$, $dT$ the quotient measures on
$S\backslash G$ and $T\backslash H$ compatible with $(dg, ds)$ and
$(dh, dt)$, where $ds$ and $dt$ correspond under $j$. For a position $n$
write $U_n = j(H)\,n\,K$ (`positionPiece`), $m_n = dh\{h : n^{-1} j(h) n \in K\}$,
and $\Psi_n(Th, k) = S\,j(h)\,n\,k$ (`positionMap`).

The proof does not use the right invariance of $dg$. Its main step is an exact
pushforward identity:

$$
(\Psi_n)_*\bigl(dT \otimes dg|_K\bigr) = m_n \cdot dS|_{S\backslash U_n}.
\qquad (\ast)
$$

## The pieces

- `mem_positionPiece_iff`: $g \in U_n$ iff $(j(h)n)^{-1} g \in K$ for some
  $h \in H$.
- `mul_mem_positionPiece`: $U_n$ is stable under left multiplication by $j(H)$.
- `leftQuotientMap_mem_image_positionPiece`: when $S = j(T)$, the class $Sg$
  lies in the image of $U_n$ exactly when $g \in U_n$. If $Sg = Sg'$ with
  $g' \in U_n$, then $g g'^{-1} = j(t)$ for some $t \in T$, and
  $g = j(t)g' \in U_n$.
- `isOpen_positionPiece`: $U_n$ is the union over $h$ of the open sets
  $(j(h)n)\,K$. So $U_n$ is open, and its image in $S\backslash G$ is open
  because the quotient map is open.

## Pushforward in the group

`map_positionProduct` shows, for left invariant s-finite $dg$ and $dh$,

$$
(\,(h,k) \mapsto j(h)\,n\,k\,)_*\bigl(dh \otimes dg|_K\bigr) = m_n \cdot dg|_{U_n}.
$$

Test against a measurable $f \ge 0$. By left invariance of $dg$, the inner
integral $\int_K f(j(h)nk)\,dg(k)$ equals
$\int_G \mathbf 1_K((j(h)n)^{-1}g)\, f(g)\,dg$. Tonelli swaps the two
integrals. The $dh$-mass of $\{h : (j(h)n)^{-1} g \in K\}$ is $0$ when
$g \notin U_n$, since the set is then empty. When $g = j(h_0)nk_0$ the set is
the left translate by $h_0$ of $\{h : n^{-1}j(h)n \in K\}$. Its mass is then
$m_n$ by left invariance of $dh$. The result is $m_n \int_{U_n} f\,dg$.

## Pushforward to the quotient

`map_positionMap` proves $(\ast)$. Choose a continuous normalizing function
$\rho \ge 0$ for $S$ (`exists_continuous_isNormalizingFunction`), so that
$\int_S \rho(sb)\,ds = 1$ for every $b$. Transporting along
$ds = j_*dt$ gives $\int_T \rho(j(t)b)\,dt = 1$. Set
$F(g) = f(Sg)\,\rho(g)$ for a measurable $f \ge 0$ on $S\backslash G$.

1. Fix $k$. Because $j(T) \subseteq S$, $F(j(th)nk) = f(S\,j(h)nk)\,\rho(j(t)j(h)nk)$.
   Integrating over $T$ and using the normalization gives
   $f(S\,j(h)nk)$. The quotient integral formula for $(dh, dt, dT)$
   (`IsCompatible.lintegral_eq_lintegral_quotientAverageENNReal`) then gives
   $\int_{T\backslash H} f(\Psi_n(q,k))\,dT(q) = \int_H F(j(h)nk)\,dh$.
2. Tonelli and the group pushforward turn the left side of $(\ast)$, tested
   against $f$, into $m_n \int_{U_n} F\,dg$.
3. The Weil formula with normalizing function
   (`IsCompatible.lintegral_eq_lintegral_mul_comp`), applied to
   $f \cdot \mathbf 1_{S\backslash U_n}$, gives
   $\int_{S\backslash U_n} f\,dS = \int_G \mathbf 1_{S\backslash U_n}(Sg)\,f(Sg)\,\rho(g)\,dg$.
   By the saturation lemma $\mathbf 1_{S\backslash U_n}(Sg) = \mathbf 1_{U_n}(g)$,
   so this is $\int_{U_n} F\,dg$.

The two measures agree on all measurable $f \ge 0$, hence are equal.

## The statement

Fix a finite family $n_i$ with pairwise disjoint pieces $U_{n_i}$, and an
integrable measurable $\Phi$ on $S\backslash G$ whose support lies over
$\bigcup_i U_{n_i}$.

- Positivity of $m_{n_i}$: the set $\{h : n_i^{-1}j(h)n_i \in K\}$ is open and
  contains $1$, and $dh$ is a Haar measure.
- Finiteness of $m_{n_i}$: the set is the preimage under the closed embedding
  $j$ of the compact set $n_i K n_i^{-1}$. It is compact, so its mass is finite.
- Integrability: by $(\ast)$, $\Phi$ is integrable for the pushforward
  measure $m_{n_i} \cdot dS|_{S\backslash U_{n_i}}$, and `integrable_map_measure`
  pulls this back to $\Phi \circ \Psi_{n_i}$ on $dT \otimes dg|_K$.
- Each summand: Fubini, `integral_map` and $(\ast)$ give
  $\int_K \int_{T\backslash H} \Phi(\Psi_{n_i}(q,k))\,dT\,dg = m_{n_i}
  \int_{S\backslash U_{n_i}} \Phi\,dS$. Multiplying by $m_{n_i}^{-1}$ leaves
  $\int_{S\backslash U_{n_i}} \Phi\,dS$.
- The sum: by disjointness and the saturation lemma, the images
  $S\backslash U_{n_i}$ are pairwise disjoint. By the support hypothesis,
  $\Phi = \sum_i \mathbf 1_{S\backslash U_{n_i}} \Phi$ pointwise. Integrating term by term gives
  $\int \Phi\,dS = \sum_i \int_{S\backslash U_{n_i}} \Phi\,dS$.

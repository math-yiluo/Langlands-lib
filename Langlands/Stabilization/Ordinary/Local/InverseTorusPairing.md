# Inverting the dual point in the Tate–Nakayama factors

`Langlands.Stabilization.Ordinary.Local.InverseTorusPairingStatement`
addresses the two Tate–Nakayama factors in Arthur, *A stable trace
formula III*, Lemma 6.2, p. 78, over a nonarchimedean local field $F$.
Let $K$ be a separable closure of $F$ and $\Gamma=\operatorname{Gal}(K/F)$.

For any $F$-torus $T$, $c\in H^1(F,T)$, $\kappa\in\widehat T^\Gamma$
and $v\in\mathbb C^\times$, the pairing has value $v$ at $(c,\kappa)$
if and only if it has value $v^{-1}$ at $(c,\kappa^{-1})$.
This uses `LocalDuality.HasTorusValue`. Langlands and Shelstad, *On the
definition of transfer factors*, §3.2, p. 22, take $c$ to be the
splitting invariant of $T_{\rm sc}$ in $\Delta_I$. In §3.4, p. 26, the
relative definition of $\Delta_{III_1}$ uses the invariant in $H^1(F,U)$
for the quotient torus $U$ of the two simply connected tori by the
antidiagonal central subgroup. The pairing assertion applies once those
classes and the corresponding fixed dual points are given.

For the quasi-split definition of $\Delta_{III_1}$ in §3.4, p. 25,
the statement also specializes to `TransferFactor.Invariant`.
Fix an `AlgebraicFundamentalGroup.Choice` for $G$, with maximal torus
$T$, derived cover $G_{\rm sc}$ and inverse image $T_{\rm sc}$ of $T$.
Take rational points $\gamma_G\in G(F)$ and $\gamma_T\in T(F)$.
Assume that every $g\in G(K)$ commuting with the image of $\gamma_T$
belongs to the image of $T(K)$. This is the geometric centralizer
condition used from strong regularity in characteristic zero.

Then any two classes satisfying `IsInvariantClass` agree. For any
$s\in\widehat T$, the relation `IsDeltaIIIOneValue` holds at $(s,v)$
if and only if it holds at $(s^{-1},v^{-1})$. The chosen function satisfies
$$
\texttt{deltaIIIOne}(\gamma_G,\gamma_T,s^{-1})
=\texttt{deltaIIIOne}(\gamma_G,\gamma_T,s)^{-1}.
$$
This also covers its default value $1$ when the relation has no value.
No assertion of existence of a matching element or an admissible
embedding is needed. The group-scheme assertion uses the formula of the
quasi-split case and needs no separate quasi-split hypothesis.

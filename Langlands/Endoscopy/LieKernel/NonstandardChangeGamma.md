# Equal changes of Weil index along a nonstandard triple

The module `Langlands.Endoscopy.LieKernel.NonstandardChangeGamma` proves the index
assertion of `NonstandardChangeStatement` from the single-group statements
`WeilRootChangeStatement` and `KernelChangeStatement`, taken as hypotheses `hW` and `hK`.
`gamma_change` states that for compatible pairs of kernels $(P,Q)$ and $(P',Q')$ for a
`LeviTriple` and one corresponding pair $(z,w)$,
$$
\gamma(P')\gamma(Q)=\gamma(P)\gamma(Q').
$$
The proof is independent of both pointwise comparisons and of transfer.

## Lemmas

- `mem_cartan_map`: an automorphism commuting with the rational adjoint action preserves
  each Cartan $\mathfrak t_x=\ker\operatorname{ad}x$ (`ChangeCartan.map_lie`).
- `intertwine`: let both pairs be compatible along the same identification
  $e:\mathfrak t_x\to\mathfrak t_y$, and let $\tau_A,\tau_B$ relate the Fourier pairings,
  $\psi'(B'(v,w))=\psi(B(v,\tau w))$. Then $e\circ\tau_A=\tau_B\circ e$ on $\mathfrak t_x$.
  For $u=e(u_0)$ both $\psi(Q(u,\tau_B e v))$ and $\psi(Q(u,e\tau_A v))$ equal
  $\psi'(P'(u_0,v))$. The restricted form of $Q$ is nondegenerate because its self-dual
  measure is a Haar measure (`ChangeMeasures.cartanForm_nondegenerate`), and
  `ChangeAutomorphism.eq_of_character_pairing` concludes.
- `self_mem_centralizer`, `identify_point`: the identification carries $z$ to $w$.
- `isSplitTorus_chart`: the torus of a regular chart splits over $K$.
- `gamma_algebra`: the final cancellation in $\mathbb C$.

## Proof of `gamma_change`

Write the corresponding pair as $z\in C_A(X)$, $w\in C_B(j_*X)$. Both compatibilities
supply identifications of the centralizers, and these coincide by
`identifiesCentralizersUnique`. `KernelChangeStatement` supplies $\tau_A$ on
$\mathfrak g_A$ and $\tau_B$ on $\mathfrak g_B$, and `intertwine` gives
$e(\tau_Az)=\tau_Bw$. `WeilRootChangeStatement` at $z$ and at $w$ supplies charts $C_A$,
$C_B$, tangents $t'_A$, $t'_B$ representing $\tau_Az$, $\tau_Bw$, `a`-data $a,a'$ and
$$
\gamma(P')\gamma_{P,\mathfrak t_z}=\gamma(P)\gamma_{P',\mathfrak t_z}S_A,\qquad
\gamma(Q')\gamma_{Q,\mathfrak t_w}=\gamma(Q)\gamma_{Q',\mathfrak t_w}S_B .
$$

1. The Cartan indices agree, $\gamma_{Q,\mathfrak t_w}=\gamma_{P,\mathfrak t_z}$ and
   $\gamma_{Q',\mathfrak t_w}=\gamma_{P',\mathfrak t_z}$. The isometry $e$ identifies the
   half phases, so `WeilProof.weilIndex_halfPhase_linearEquiv` applies.
2. The sign products agree, $S_B=S_A$. `exists_triple_root_equiv` gives an equivariant
   bijection $\varphi$ of the chart roots. The chart points and the tangents $t'$ are
   related through $e$, by `identify_point` and the intertwining. So
   $a_B(\beta)=c_\beta a_A(\varphi\beta)$ and $a'_B(\beta)=c_\beta a'_A(\varphi\beta)$,
   and the ratios $a'/a$ correspond. The `a`-data are Galois equivariant, so
   `NonstandardChangeSigns.prod_sign_eq` applies.
3. The Cartan index $\gamma_{P,\mathfrak t_z}$ has norm one, hence is nonzero, and
   `gamma_algebra` gives the identity.

The single-group calculation of the Cartan and symmetric-root contributions follows
J.-L. Waldspurger, *Le lemme fondamental implique le transfert* (1997), §§3.1–3.2,
pp. 162–165. In the ordinary endoscopic comparison there, the symmetric orbits outside
$H$ contribute to the transfer-factor ratio in §3.2 (2).

For the nonstandard comparison, Waldspurger, *L'endoscopie tordue n'est pas si tordue*
(15 May 2006), §1.7 (1)(b), p. 13, gives a bijection of the full root sets with
$j^*\beta=b_\beta\alpha$ and $b_\beta\in\mathbb Q_{>0}$. Applying this relation at
both toral points in step 2 gives
$$
\frac{\beta(j_*X')}{\beta(j_*X)}
=\frac{b_\beta\,\alpha(X')}{b_\beta\,\alpha(X)}
=\frac{\alpha(X')}{\alpha(X)}.
$$
This cancellation in `gamma_change` matches every symmetric-orbit factor.

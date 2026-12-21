# The term Δ_III₂ of the transfer factor

This module states the term $\Delta_{III_2}$ of Langlands–Shelstad, *On the
definition of transfer factors* (Math. Ann. 278, 1987), §3.5. The endoscopic datum
is the Library's dual-side `EndoscopicDatum L a` over a matrix L-group
`L : TwistedMatrixLGroup W` (module `Langlands.Endoscopy.Data.Basic`). The
χ-data embeddings are those of `Langlands.Endoscopy.TransferFactor.ChiEmbedding`.

## The definition in LS §3.5

Fix Borel subgroups $B_H\supset T_H$ and $B\supset T$. Choose them so that the
isomorphism $\hat T_H\to\mathcal T_H\to\mathcal T\to\hat T$ they give is dual to the
admissible embedding $T_H\to T$. χ-data $\{\chi_\alpha\}$ for $T$ give admissible
embeddings $\xi_T\colon{}^LT\to{}^LG$ and $\xi_{T_H}\colon{}^LT_H\to{}^LH$ (LS §2.6),
and
$$\xi\circ\xi_{T_H}=a\,\xi_T$$
for a 1-cocycle $a$ of $W_F$ in $\hat T$. Then
$\Delta_{III_2}(\gamma_H,\gamma_G)=\langle a,\gamma\rangle$. Here $\gamma\in T(F)$ is
the image of $\gamma_H$, and $\langle\,,\rangle$ is the pairing of
$H^1(W_F,\hat T)$ with $T(F)$ given by the Langlands correspondence for tori.

## Definitions

- `IsGaloisRootPairing ρX ρY P` says that the Galois actions on $X=X^*(T)$ and
  $Y=X_*(T)$ preserve the pairing, and that each $\sigma$ carries every root to a root
  and its coroot to the coroot of that root.
- `IsRootSubpairing P PH` says that the root pairing `PH` of $T_H$ has the same
  pairing as `P`, and that its roots and coroots are among those of `P`. This is the
  identification of $R(H,T_H)$ with a subset of $R(G,T)$ by the admissible embedding
  $T_H\to T$, which also identifies the character lattices and Galois actions of
  $T_H$ and $T$. So both root pairings are on the same lattices $X$, $Y$.
- `dualAct q ρY w t` is the action $(\sigma t)(y)=t(\sigma^{-1}y)$ of $w$, through
  $\sigma=q(w)$, on $\hat T=\operatorname{Hom}(Y,\mathbb C^\times)$.
  `IsDualCocycle q ρY c` says that $c\colon W\to\hat T$ is a 1-cocycle for this action.
- `IsTorusPairing q ρY pair` says that `pair` sends each function $W\to\hat T$ to a
  character of a commutative group $T$ (the group $T(F)$). On cocycles the map must
  be multiplicative, and on coboundaries $w\mapsto\sigma_w(t)\,t^{-1}$ it must give
  the trivial character. These are properties of the Langlands correspondence
  $H^1(W_F,\hat T)\to\operatorname{Hom}(T(F),\mathbb C^\times)$ (Langlands; Borel,
  *Automorphic L-functions*, Corvallis 1979, §9). They do not characterize it.
- `IsDeltaIIITwoCocycle D P b PH bH ρX ρY q χ j x xH s₀ sH c` says the following:
  - $(j,x,s_0)$ is a Γ-splitting of ${}^LG$ = `L.group` (`IsDualSplitting` for the
    root pairing `P` with base `b`);
  - $(j,xH,sH)$ is a Γ-splitting of $\mathcal H$ = `D.group` for `PH` with base `bH`;
  - there are χ-data embeddings $c_G$ into `L.group` and $c_H$ into `D.group`
    (`IsChiEmbedding`, both for the same χ-data `χ`) with $c_H(w)=j(c(w))\,c_G(w)$
    for all $w$.

  Using the same $j$ for both splittings is the condition on $B_H$ and $B$ above. The
  Γ-splitting of `D.group`, with its section $s_H$, makes $\mathcal H$ the L-group
  ${}^LH=\hat H\rtimes W$ and $\xi$ the inclusion. A different section with the same
  image gives a different L-embedding $\xi$; as in LS, the factor depends on $\xi$.
- `IsDeltaIIITwoValue D P b PH bH ρX ρY q pair γT χ j x xH s₀ sH v` says that the
  data satisfy `IsGaloisRootPairing` for `P` and `PH`, `IsRootSubpairing P PH` and
  `IsTorusPairing`, and that $v=$ `pair c γT` for a cocycle $c$ as in
  `IsDeltaIIITwoCocycle`. Here `γT` is the point $\gamma\in T(F)$.
- `deltaIIITwo ...` is a value satisfying `IsDeltaIIITwoValue` when one exists, and $1$
  otherwise. `isDeltaIIITwoValue_deltaIIITwo` states that it satisfies the relation
  when a value exists.

## Scope and what is not proved here

- The Library has no Langlands correspondence for tori. It enters as the input
  `pair`, constrained only by `IsTorusPairing`. With the Langlands correspondence as
  `pair`, `IsDeltaIIITwoValue` is LS's definition.
- The relation has witnesses only when $\mathcal H$ admits a section $s_H$ that
  preserves a splitting of $\hat H$, that is, when $\xi$ is an L-embedding of ${}^LH$.
  The general case, where LS pass to a z-extension of $H$, is not treated here.
- These definitions are relations. The following facts are not proved: the
  function $c$ is a cocycle; its class does not depend on the choices of the
  χ-data embeddings, of $B_H$, $B$ or of the Γ-splittings (LS §§2.6.1–2.6.2, §3.5);
  and the dependence on the χ-data is as in Lemma 3.5.A.

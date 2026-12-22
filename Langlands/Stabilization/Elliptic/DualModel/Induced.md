# The representation induced from the pinned outer action

Let $Q$ be a finite group with a homomorphism $\varphi:Q\to\operatorname{Aut}(D)$ to the
automorphisms of the based root datum `D` (`basedAutomorphisms D.datum D.base`). Each based
automorphism acts on the pinned complex dual group $\widehat G$ through
`Ngo.dualPinnedAction`. On complex points this is `Ngo.dualPointAction`, written
$h\mapsto\theta_q(h)$ below.

The module builds the representation of $\widehat G$ induced in the usual way from the
Chevalley embedding $\iota$ of `Chevalley`:

- `block D φ q` is $\iota\circ\theta_{\varphi(q)^{-1}}$, a matrix representation of
  $\widehat G$ of size $n_0$.
- The index set `Idx` is $Q\times\{1,\dots,n_0\}$ as a sigma type, numbered by `idxEquiv`.
  `bigRep` is the direct sum of the blocks reindexed to $\operatorname{Fin}(|Q|\,n_0)$
  (`bigN`), and `rep D φ` is its homomorphism on complex points.
- `rep_apply`: the matrix `rep D φ h` is block diagonal, with block
  $\iota(\theta_{\varphi(q)^{-1}}h)$ at $(q,q)$. `rep_injective` follows from injectivity of
  the block at $q=1$.
- `blockPerm p` translates the block index by $p^{-1}$, `permUnit` is the invertible
  permutation matrix of a permutation, and `blockShift D : Q →* GL` sends $p$ to the
  permutation matrix of `blockPerm p`.
- `blockShift_conj` is the intertwining relation
  $$S(p)\,\rho(h)\,S(p)^{-1}=\rho\bigl(\theta_{\varphi(p)}(h)\bigr).$$
  The block of index $q$ of the left side is the block of index $p^{-1}q$ of $\rho(h)$, and
  $\theta_{\varphi(p^{-1}q)^{-1}}=\theta_{\varphi(q)^{-1}}\circ\theta_{\varphi(p)}$.

So the outer action of $Q$ on $\widehat G$ is realized by conjugation with permutation
matrices. This is the matrix form of the semidirect product
$\widehat G\rtimes Q$ that underlies the L-group (Borel, *Automorphic L-functions*, Proc.
Sympos. Pure Math. 33 (1979), part 2, §2).

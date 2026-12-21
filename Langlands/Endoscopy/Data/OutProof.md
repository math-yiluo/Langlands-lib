# Proof of the kernel of Aut(G') → Out(G') for reductive matrix models

This module proves `Langlands.Endoscopy.Data.OutKernelStatement` as the theorem
`Langlands.Endoscopy.Data.outKernel_eq`. The statement is in `Langlands.Endoscopy.Data.Out`.
Let `L` be a twisted matrix L-group whose dual group $\hat G$ = `L.dual` is a reductive model
(`IsReductiveModel`): Zariski closed in $\mathrm{GL}_n(\mathbb C)$ and stable under conjugate
transpose. Then every endoscopic datum `D` satisfies
$$\texttt{D.outKernel} = \hat G' \sqcup (Z(\hat G) \cap \texttt{D.aut}).$$
Here $\hat G'$ = `D.dual` and the join is taken in the lattice of subgroups. This is the
computation of the kernel of $\mathrm{Aut}(G') \to \mathrm{Out}(G')$ in Kottwitz and Shelstad,
*Foundations of twisted endoscopy*, Astérisque 255 (1999), §2.1, pp. 18–19. The Lean proof follows
a matrix route of its own, described below.

## Auxiliary results

- `isPolynomiallyDefined_dual`: a Zariski closed dual group (`MatrixLGroup.Algebraic`) is
  `IsPolynomiallyDefined`. Take the polynomials in the matrix entries vanishing on $\hat G$,
  renamed into the coordinate ring of $\mathrm{GL}_n$.
- `twist_conj_mem_dual`: conjugation by the twist `L.twist` preserves $\hat G$.
- `EndoscopicDatum.s_conj_mem_dual`: conjugation by $\tilde s$ = `D.s` preserves $\hat G$. Write
  $\tilde s = (\tilde s \, \theta^{-1}) \, \theta$ with $\tilde s \, \theta^{-1} \in \hat G$
  (`D.s_mem`), where $\theta$ is the twist.

## The proof of `outKernel_eq`

By `EndoscopicDatum.outKernel_eq_of_centralizer` (module `Langlands.Endoscopy.Data.OutReduction`),
it suffices to prove the following. Let $c \in \hat G$ commute with $\hat G'$ and satisfy
$c \tilde s c^{-1} = z \tilde s$ with $z \in Z(\hat G)$. Then $g^{-1} c \in Z(\hat G)$ for some
$g \in \hat G'$.

The group $\hat G$ is closed (`StandardOutKernel.isClosed_dual`), polynomially defined,
connected, and stable under $g \mapsto g^*$. Its compact part $\hat G \cap U(n)$ is connected
(`isConnected_dual_unitary`). Its Lie algebra is stable under multiplication by $i$
(`smul_I_mem_lieSubmodule`).

**Step A (finite order).** The element $\tilde s$ is semisimple (`D.semisimple`).
`exists_finiteOrder_replacement` gives $d_0$ with $d_0^m = 1$ such that conjugation by $d_0$ is a
complex polynomial in conjugation by $\tilde s$, and every matrix commuting with $d_0$ commutes
with $\tilde s$. Then conjugation by $d_0$ preserves the Lie algebra of $\hat G$
(`conjLin_mem_of_sum`). Since $\hat G$ is connected, $d_0$ normalizes $\hat G$
(`conj_mem_of_conjLin_mem`). By `commutator_central`, $w = c d_0 c^{-1} d_0^{-1}$ lies in
$\hat G$ and is central in it.

**Step B (unitarity).** `exists_normalizer_conj_unitary` (module
`Langlands.Endoscopy.Data.OutNormalizerUnitary`) gives $b$ normalizing $\hat G$ such that
$d = b^{-1} d_0 b$ is unitary. Then $d^m = 1$ and $d$ normalizes $\hat G$.

**Step C (the core).** Let $G'$ be the subgroup $b^{-1} \hat G' b$. For $X$ in the Lie algebra
of $\hat G$ with $d X d^{-1} = X$, put $Y = b X b^{-1}$. Then $Y$ lies in the Lie algebra of
$\hat G$ and is fixed by conjugation by $d_0$. So $tY$ commutes with $d_0$, hence with $\tilde s$,
for all real $t$. The path $t \mapsto \exp(tY)$ is connected, starts at $1$, and stays in
$\{g \in \hat G : \tilde s g = g \tilde s\}$. Hence $\exp(Y)$ lies in the identity component of
this centralizer, which is $\hat G'$ (`EndoscopicDatum.mem_dual_iff`). So
$\exp X = b^{-1} \exp(Y) b \in G'$. The element $c' = b^{-1} c b \in \hat G$ commutes with $G'$,
and $c' d c'^{-1} d^{-1} = b^{-1} w b$ is central in $\hat G$. The core theorem
`exists_mem_inv_mul_central` (module `Langlands.Endoscopy.Data.OutCentralizerCore`) gives
$g' \in G'$ with $g'^{-1} c'$ in $\hat G$ and central there.

**Conclusion.** Put $g = b g' b^{-1} \in \hat G'$. Then
$g^{-1} c = b (g'^{-1} c') b^{-1}$ lies in $\hat G$, because $b$ normalizes $\hat G$. It commutes
with every $y \in \hat G$, because $g'^{-1} c'$ commutes with $b^{-1} y b \in \hat G$. So
$g^{-1} c \in Z(\hat G)$.

The proof uses the modules `Langlands.Endoscopy.Data.OutReduction`, `OutFiniteOrder`,
`OutComplexLie`, `OutUnitaryConnected`, `OutNormalizerUnitary` and `OutCentralizerCore` (with
`OutFixedTorus`, `OutUnitaryForm`, `OutPositive`, `OutTorusLattice`, `OutTorusRoots` and
`OutFinitePattern` behind them). It depends on the axioms `propext`, `Classical.choice` and
`Quot.sound` only.

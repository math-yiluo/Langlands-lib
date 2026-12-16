# The signed antidiagonal in split types B and C

`Langlands.Endoscopy.SplitBC.signedForm` proves
[`SignedFormStatement`](SplitBCStatement.md#form-conventions) over $\mathbb C$.
For either family and every rank $n$, the diagonal matrix $C$ defined by
`signedChange` is invertible and satisfies $C^t Q C=S$. Here $Q$ is
[`gram`](SplitBC.md) and $S$ is the matrix
[`Shimura.KottwitzDual.signedAntidiagonal`](../../Shimura/Unitary/KottwitzDualGroup.md)
used in the GL twist. This is a comparison of bilinear forms, with ordinary
transpose. It makes no assertion about transport of pinnings.

Write $c_k=C_{kk}$, indexing from zero in dimension $d$. The proof uses
`Matrix.isUnit_diagonal` and `Pi.isUnit_iff` to reduce invertibility to the
nonvanishing of each $c_k$. The three branches of `signedChange` give $1$,
a power of $-1$, or a power of $\mathrm i$, all nonzero.

Left and right diagonal multiplication give $(C^tQC)_{kj}=c_k Q_{kj} c_j$.
Off the antidiagonal both sides vanish. On it, put $r=d-1-k$ so that
$k+r+1=d$. The desired entry is $(-1)^k$.

* If $k<n$, then $r\ge n$, and $c_k=Q_{kr}=1$ while $c_r=(-1)^k$.
* If $r<n$, then $k\ge n$, and $c_k=(-1)^r$ while $c_r=1$. For the
  symplectic form $Q_{kr}=-1$, so the entry is $(-1)^{r+1}$. Since
  $k+r+1=2n$, the exponents $r+1$ and $k$ have the same parity. For the
  odd orthogonal form $Q_{kr}=1$, and $k+r=2n$ gives the same parity for
  $r$ and $k$. Lean uses `neg_one_pow_congr` in both cases.
* If $k,r\ge n$, then $d=2n+1$ and $k=r=n$. The middle entry is
  $\mathrm i^n\cdot 1\cdot\mathrm i^n=(\mathrm i\cdot\mathrm i)^n=(-1)^n$.

At rank zero there are no symplectic entries and only the middle orthogonal
entry. The same argument covers both cases.

The calculation follows from the displayed Library definitions. The signs
of $Q$ come from AGIKMS, `agikms-2410-13504-v3-pdf`, Appendix A.3,
pp. 140–141, PDF SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
The symplectic blocks are $J_n$ above and $-J_n$ below the diagonal, and
the odd orthogonal matrix is $J_{2n+1}$, with $J_m$ the antidiagonal of ones.

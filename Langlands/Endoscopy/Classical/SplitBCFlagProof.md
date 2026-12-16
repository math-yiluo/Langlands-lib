# The isotropic flag for split symplectic and odd special orthogonal groups

`Langlands.Endoscopy.SplitBC.flagStatement` proves
[`FlagStatement`](SplitBCStatement.md) over every characteristic-zero
field $F$ and for every $n\ge 0$. It identifies the upper triangular subgroup
of each [matrix group](SplitBC.md) both as a flag stabilizer and as the
product of the specified diagonal torus and upper unitriangular subgroup.

The conventions come from Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, §§1.1–1.2, pp. 16–17 (local field and splitting),
and §A.3, pp. 140–141 (forms and triangular and diagonal subgroups),
`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
The proof below derives the assertions by matrix algebra, so it needs no
local field structure.

## Antidiagonal pairing

Number coordinates from zero and write $\bar i=d-1-i$, where $d=2n$ for
$\mathrm{Sp}$ and $d=2n+1$ for odd $\mathrm{SO}$. In row $i$ of the Gram
matrix $Q$ the only nonzero entry is $q_i=Q_{i,\bar i}$. It equals $-1$
in the last $n$ symplectic rows and $1$ everywhere else on the antidiagonal.
Thus $(Qv)_i=q_i v_{\bar i}$. Evaluating at $\bar i$ recovers $v_i$ by
cancellation, proving injectivity and hence invertibility of $Q$.

For $k\le n$ the first $k$ coordinate vectors are a linearly independent
family indexed by `Fin k`. Their span $V_k$ has dimension $k$.
Induction on the span and expansion in the coordinate basis give
$v\in V_k$ exactly when $v_i=0$ for $i\ge k$ (`mem_flag`). If $v,w\in V_k$,
each term $v_i q_i w_{\bar i}$ vanishes. Indeed $i<k$ implies $\bar i\ge k$
since $2k\le d$. This proves total isotropy.

## Recovering the full triangular condition

For an invertible $g$, equality $gV_k=V_k$ amounts to preservation by both
$g$ and $g^{-1}$, by applying the inverse to the reverse inclusion.
The inclusion $gV_k\subseteq V_k$ means exactly that $g_{ij}=0$ whenever
$j<k\le i$, by testing the basis vectors. An upper triangular matrix and
its inverse satisfy these conditions for every $k$.

Conversely, suppose $g$ lies in the classical group and fixes the flag
through $V_n$. From $g^tQg=Q$, take the $(j,\bar i)$ entry of
$g^tQ=Qg^{-1}$ to obtain the identity `reflected`

$$g_{ij} q_i=q_j(g^{-1})_{\bar j,\bar i}.$$

Take $j<i$. If $j<n$, preservation of $V_{j+1}$ gives $g_{ij}=0$.
If $n\le j$, then $\bar i<n$ and $\bar i<\bar j$. Preservation of
$V_{\bar i+1}$ by $g^{-1}$ kills the entry on the right. Cancelling $q_i$
proves the remaining zeros in `borel_iff`.

## Extracting the diagonal factor

For an upper triangular group element put $a_i=g_{ii}$. In the $(i,i)$
entry of $gg^{-1}=1$ only the product of the diagonal entries survives.
The reflection identity at $(\bar i,\bar i)$ gives
$(g^{-1})_{ii}=a_{\bar i}$, so $a_i a_{\bar i}=1$. If both $i$ and
$\bar i$ are at least $n$, then $d=2n+1$ and $i=\bar i=n$. In this case
$\det g=1$. In the triangular determinant formula, reversal is a fixed-point-free
involution on the indices other than $n$. Their product of diagonal entries
is one by `Finset.prod_involution`. This leaves $a_n=1$ (`middle_diag`).

Take the units with values $a_i$ and inverses $a_{\bar i}$ for $i<n$.
Their image under `diagonal` is $D=\operatorname{diag}(a_i)$, including
the middle value in odd dimension. The paired products show entrywise that
$D^tQD=Q$, and $\det D=\det g$ gives the special determinant condition
when required. Hence $D$ belongs to `torus`. The upper triangular element
$u=D^{-1}g$ satisfies $a_i u_{ii}=a_i$ by $Du=g$, so every $u_{ii}=1$.
This gives the required factorization, and every such product is upper
triangular by subgroup closure. At $n=0$ the symplectic matrix has size
zero and the odd orthogonal determinant has just the middle factor.

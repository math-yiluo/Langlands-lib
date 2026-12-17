# Transport of stable subtraction along matched towers

`Langlands.Endoscopy.Weighted.StableTower.transport` proves
[`TransportStatement`](StableTower.md). Write $S_D$ and $S_C$ for the stable
values obtained from the trivial-character inputs $J$ and $K$ on towers
$D$ and $C$. Suppose `D.Matches C R a` and $J(i)=a(i,j)K(j)$ whenever
$R(i,j)$. Then for every such pair,

$$
S_D(i)=a(i,j)S_C(j).
$$

Use well-founded induction on `D.dim i`, proving the identity for all
related $j$ at once. Fix such a $j$ and choose the bijection $e$ of proper
parameters supplied by `Matches` at $(i,j)$. Write $i_s$ and $j_{e(s)}$
for the corresponding children, and $d_s$ and $c_{e(s)}$ for the two
indices. The children are related and `D.decrease` gives
$\dim_D(i_s)<\dim_D(i)$. By induction, followed by preservation of the
index and the scalar,

$$
d_s^{-1} S_D(i_s)
= d_s^{-1} a(i_s,j_{e(s)}) S_C(j_{e(s)})
= a(i,j)\, c_{e(s)}^{-1} S_C(j_{e(s)}).
$$

Indeed, `stable_eq` at the two nodes and the input identity give the same
leading term $a(i,j)K(j)$ on both sides after distributing $a(i,j)$ over
the subtraction. `Finset.mul_sum` moves that scalar inside the second sum.
The displayed equality now identifies the summands under `Fintype.sum_equiv`
with $e$, using commutativity to put the scalar first. Reindexing by
parameters preserves the multiplicity of a child reached in several ways.
The same proof handles empty parameter types, and it never divides by
$a(i,j)$, so zero scalars are allowed.

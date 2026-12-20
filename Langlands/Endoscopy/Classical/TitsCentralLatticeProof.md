# The returning coroot sum lies in the split center

`Langlands.Endoscopy.ClassicalTits.centralLattice` proves
[`CentralLatticeStatement`](TitsLevi.md). Write $L,M,N$ for the three
standard Levi data and $a,b$ for the relative maps from $L$ to $M$ and
from $M$ to $N$. In the [source coordinates](TitsMatrix.md), let

$$R=\{x>0 : -ax>0,\ bax>0\},\qquad D=\sum_{x\in R}x.$$

Here $x>0$ denotes membership in the positive absolute coroot system.
The proof shows that $ba$ is relative, that $R$ misses the source Levi
coroots, and that $D$ lies in `L.splitCenter`. This last assertion holds
in the integral lattice, before evaluating a cocharacter at $-1$.

## The three signs

The formula for the sign bit of a composite gives $(ba)x=b(ax)$.
Validity, intertwining of the Galois generators and transport of the
positive Levi systems then compose (`Levi.Relative.comp`). A signed
permutation acts injectively, so transport onto a positive Levi system
also detects membership in it (`Levi.Relative.act_mem_pos_iff`).

The vector $(n,n-1,\ldots,1)$ pairs strictly positively with every positive
coroot, by the four coordinate shapes in `Coroot.positive_iff`. Thus
opposite coroots cannot both be positive. For $x\in R$, the vector $ax$
cannot be a positive coroot of $M$, since $-ax>0$. By transport, neither
$x$ nor $bax$ can belong to the respective positive Levi systems of $L$
and $N$. Also $-ax$ cannot belong to that of $M$, since then $-bax$
would be positive. This proves `Levi.Relative.returning_off_levi`.

For a standard Levi, a positive coroot outside its Levi system pairs
strictly positively with its level, by dominance and the definition of the
Levi system. Changing the coroot by a multiple of a Levi coroot preserves
this pairing. If the new vector is an absolute coroot, it must still be
positive, since a negative coroot pairs nonpositively with the level.
This is `Levi.Standard.positive_of_displacement`.

## Reflections and the sum

For each positive Levi coroot $p$ of $L$, `Coroot.reflection` constructs a
valid signed permutation $g$ for which every lattice vector $x$ satisfies

$$x-gx=c p,\qquad c(p\cdot p)=2(p\cdot x),\qquad c\in\mathbb Z.$$

| $p$ | Action on the indicated coordinates | $c$ |
|---|---|---|
| $e_i-e_j$ | $(x_j,x_i)$ | $x_i-x_j$ |
| $e_i+e_j$ | $(-x_j,-x_i)$ | $x_i+x_j$ |
| $2e_i$ | $-x_i$ | $x_i$ |
| $e_i$ | $-x_i$ | $2x_i$ |

Replacing $x\in R$ by $gx$ changes the three positive representatives
$x,-ax,bax$ by multiples of $p,ap,bap$, respectively. These normals are
in the corresponding Levi systems. At each step the new vector is an
absolute coroot by `Coroot.act_sign`, which checks the signed images of
the four shapes and uses the prohibition on flips in type A. The level
argument therefore keeps all three representatives positive. Injectivity
and finiteness turn this inclusion into $gR=R$
(`Levi.Relative.image_returning_of_displacement`).

The source Galois generator also permutes $R$. Intertwining carries its
action to the corresponding generator at each of the other two steps,
and each generator preserves the positive system
(`Levi.Relative.image_returning_galois`). This argument allows Galois
actions with flips even in type A.

Reindexing the finite sum by each of these permutations fixes $D$
(`Coroot.fixed_sum`). For a reflection, take $x=D$ and pair $D-gD=cp$
with $p$. This gives $0=c(p\cdot p)=2(p\cdot D)$, so $p\cdot D=0$ in
$\mathbb Z$. Orthogonality to all positive Levi coroots and Galois
fixedness are exactly the two conditions for $D\in L.\mathrm{splitCenter}$.

## Source and scope

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, `agikms-2410-13504-v3-pdf`,
SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`,
§1.7, pp. 23–24 and Appendix A.6, p. 153. The Borel-pair condition of §1.7
accounts for transport of the positive Levi systems. The sum $D$ is the
coordinate version of $\lambda^\vee(w_2,w_1)$ on p. 153, with $a=w_1$ and
$b=w_2$. The proof concerns the split center of the connected source Levi.
It uses no extended Levi condition and makes no assertion about products of
matrix representatives or the disconnected center in Lemma 1.7.1.

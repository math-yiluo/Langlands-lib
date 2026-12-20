# Restricting a block expansion to the Artin norm diagonal

`Langlands.Endoscopy.Parameter.blockLambda` proves `BlockLambdaStatement`.
A single change of basis intertwines `artinLambda` for the two given
L-parameters, for every element of the Weil group. This supplies the
intertwiner required by `normalizedGamma_div`.

## Entries on the diagonal

Fix $w$ and put $z=|w|^{1/2}$ for the half power of `artinNorm F E`.
By `wdWeil`, the value of `artinLambda` at $w$ is obtained by evaluating
the parameter at $(w,\operatorname{diag}(z,z^{-1}))$. In `blockEntry`,
the symmetric power acts on the Deligne coordinate. The formula
`arthurEntry_diagonal` from `ArthurWeights` makes its $(k,l)$ entry zero
for $k\ne l$ and gives the character `WeilNorm.arthurWeight` for $k=l$.
Evaluating this character in $\mathbb C^\times$ and using $z\ne 0$,
`twisted_weight` combines its value with the Weil twist. Thus
`blockEntry_weight` gives the entry at $((x,k),(y,k))$ as

$$
\tau(w,1)_{xy}\,z^{c+d-1-2k}.
$$

For $d=1$ the only weight has $k=0$ and contributes no shift. Applying
this formula with twist `expandedExponent c d k` therefore gives the same
entry in the corresponding length-one block. Only $\tau(w,1)$ occurs,
so no restriction on the Deligne action of $\tau$ is needed.

## A common permutation

Let $B$ and $B'$ denote the two block matrices before reindexing.
If $\sigma(a)=(i,k)$, the index equivalence $f$ sends $(a,x,0)$ to
$(i,x,k)$. It combines $\sigma$ with removal of the singleton coordinate
and reassociation of the dependent pairs. The preceding calculation
shows $B(fu,fv)=B'(u,v)$ within an expanded block. Between distinct
expanded blocks both entries are zero. Indeed, `blockFamily_cross` uses
block diagonality for different $i$ and the vanishing of the symmetric
power entry for different weights of the same $i$.

`transport_blocks` uses $\pi=e\circ f\circ(e')^{-1}$ and the permutation
matrix $P$ whose row $j$ selects coordinate $\pi(j)$. Writing $M,M'$ for
the reindexed matrices, multiplication on the left permutes rows and
multiplication on the right permutes columns by the inverse. The entry
equality gives $PM=M'P$. The two given intertwining equations then yield

$$
(g'^{-1}Pg)\lambda_\phi(w)=\lambda_{\phi'}(w)(g'^{-1}Pg).
$$

The equivalence and all three factors of this invertible matrix are
independent of $w$.

The diagonal is the one in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, Lemma 1.7.3. The calculation above derives the
change of basis for the block decomposition used in Appendix A.1 from
the Library's symmetric power formula. It uses no self-duality hypothesis
or gamma-factor identity. The source is `agikms-2410-13504-v3-pdf`,
SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.

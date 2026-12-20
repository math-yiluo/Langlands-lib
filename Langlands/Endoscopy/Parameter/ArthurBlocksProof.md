# The associated L-parameter of a block-diagonal A-parameter

`Langlands.Endoscopy.Parameter.arthurBlocks` proves `ArthurBlocksStatement` of the module `TensorBlocks`, in every universe. Suppose that $g\,\psi(t)=M(t)\,g$ for every $t$, where $M(t)$ is the block-diagonal sum of the blocks `arthurBlock (τ i) (a i) (b i) t`, that is $\tau_i\boxtimes S_{a_i}\boxtimes S_{b_i}$, reindexed by $e$. Then for every enumeration $\sigma$ of the pairs $(i,j)$ with $j<b_i$, the same $g$ conjugates `associatedArtinRep ψ` to `blockFamily` of the blocks $\tau_i\,|\cdot|^{(b_i-1-2j)/2}\boxtimes S_{a_i}$, reindexed by an explicit $e'$.

This is the decomposition
$$\phi_\psi=\bigoplus_i\bigoplus_{0\le j<b_i}\tau_i\,|\cdot|_E^{(b_i-1-2j)/2}\boxtimes S_{a_i}$$
of the L-parameter $\phi_\psi(w)=\psi\bigl(w,\operatorname{diag}(|w|_E^{1/2},|w|_E^{-1/2})\bigr)$ of §1.5 of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups* (arXiv:2410.13504v3, `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`), in the block form used for the local factors of Appendix A.1 of that paper. The proof is a direct matrix computation.

## The Arthur factor at the norm diagonal

`arthurEntry_diag2` computes `GlobalGL.arthurEntry n` at $\operatorname{diag}(s,s^{-1})$ for $s\neq0$. With $A_{00}=s$, $A_{11}=s^{-1}$ and $A_{01}=A_{10}=0$, the polynomial in the definition of `arthurEntry` at column $j$ is
$$(s)^{\,n-1-j}\,(s^{-1}X)^{j}=s^{\,n-1-j}s^{-j}\,X^{j},$$
so its coefficient of $X^i$ is $s^{\,n-1-2j}$ (an integer power) when $i=j$ and $0$ otherwise. The rewriting $n-1-2j=(n-1-j)-j$ in $\mathbb Z$ uses $j<n$.

`arthurEntry_diagonal` specializes this to `WeilNorm.diagonal ν w`, which is `diag2` of $s=\sqrt{\nu(w)}$, nonzero by positivity of $\nu$. For the Artin norm this $s$ is `(artinNorm F E).half w`, the same number whose integer powers appear in `blockEntry`. The exponent therefore matches the statement's $b-1-2j$ directly, and no reversal $j\mapsto b-1-j$ is needed.

## Regrouping one block

`blockDiagonal'_regroup` is a general statement about block-diagonal matrices. Let $A_i$ be matrices on $Y_i\times B_i$ and $P_{(i,j)}$ matrices on $Y_i$. Suppose $A_i\bigl((x,j),(y,j')\bigr)$ equals $P_{(i,j)}(x,y)$ if $j=j'$ and $0$ otherwise. Then the block-diagonal sum of the $A_i$, at the entries indexed by $\langle i,(x,j)\rangle$ and $\langle i',(y,j')\rangle$, equals the block-diagonal sum of the $P_{(i,j)}$ over the pairs $(i,j)$, at $\langle (i,j),x\rangle$ and $\langle (i',j'),y\rangle$. The proof compares $i$ with $i'$ and then $j$ with $j'$, using `Matrix.blockDiagonal'_apply_eq` and `Matrix.blockDiagonal'_apply_ne`.

In the main proof, $A_i$ is `arthurBlock (τ i) (a i) (b i)` at $(t,D(t_1))$, where $D(t_1)$ = `(artinNorm F E).diagonal t.1`, and $P_{(i,j)}$ is `blockEntry F E (τ i) (b i - 1 - 2 j) (a i) t`. By `arthurEntry_diagonal` the Arthur factor of `arthurBlock` is $s^{\,b_i-1-2j}$ on the diagonal $j=j'$ and $0$ off it. The remaining factors of the two blocks agree up to the order of multiplication. Here the Weil factor is the entry of $\tau_i(w,1)$, and the Deligne factor is `arthurEntry (a i) d` at the Deligne coordinate $d$ of $t$.

## Relisting by the enumeration

`blockDiagonal'_submatrix_sigmaCongrLeft` states that relisting the blocks of a block-diagonal matrix through a bijection $\sigma$ of block indices (`Equiv.sigmaCongrLeft σ`, which sends $\langle k,x\rangle$ to $\langle\sigma k,x\rangle$) gives the block-diagonal matrix of the blocks $M_{\sigma k}$. The proof compares $k$ with $k'$ and uses the injectivity of $\sigma$.

## Assembly

The reindexing is $e'=f\cdot e$, where $f$ is `Equiv.sigmaCongrLeft σ` followed by the regrouping equivalence $\langle (i,j),x\rangle\mapsto\langle i,(x,j)\rangle$, built from `Equiv.sigmaAssoc`, `Equiv.sigmaEquivProd` and `Equiv.prodComm`. Thus $f\langle k,x\rangle=\langle(\sigma k)_1,(x,(\sigma k)_2)\rangle$ by definition. The two lemmas above give, entrywise, that $M(t,D(t_1))$ restricted along $f$ on both sides is `blockFamily` of the blocks $P_{\sigma k}$, which are the blocks in the statement. By definition of `associatedHom`, `associatedArtinRep ψ` at $t$ is $\psi\bigl(t,D(t_1)\bigr)$. The hypothesis at $(t,D(t_1))$ then gives
$$g\,\phi_\psi(t)=\operatorname{reindex}_e\bigl(M(t,D(t_1))\bigr)\,g=\operatorname{reindex}_{f\cdot e}\bigl(\texttt{blockFamily}(t)\bigr)\,g.$$
The last equality holds because reindexing by $f\cdot e$ is reindexing by $f$ followed by reindexing by $e$, and $f\circ f^{-1}$ is the identity.

The theorem uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.

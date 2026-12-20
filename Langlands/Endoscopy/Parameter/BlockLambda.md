# The infinitesimal parameter of a block-diagonal L-parameter

`BlockLambdaStatement` shows that a block $\tau|\cdot|^{c/2}\boxtimes S_d$ and its expansion into $d$ blocks of Deligne length one have conjugate infinitesimal parameters. The infinitesimal parameter is `artinLambda`, $w\mapsto\phi(w,\mathrm{diag}(|w|^{1/2},|w|^{-1/2}))$, where $|\cdot|$ is the Artin norm `artinNorm`. Conjugacy of infinitesimal parameters is the hypothesis of `normalizedGamma_div`, which reduces a quotient of normalized gamma factors to a quotient of monodromy factors. `BlockGammaStatement` then evaluates each monodromy factor.

## Definitions

`expandedExponent c d k` is the integer $c+d-1-2k$. For $k<d$, the $k$-th block of the expansion of $\tau|\cdot|^{c/2}\boxtimes S_d$ is $\tau|\cdot|^{(c+d-1-2k)/2}\boxtimes S_1$.

## Statement

The data are:

- two L-parameters $\phi,\phi'$ of dimension $N$ for the Weil group of $E$;
- a finite family of L-parameters $\tau_i$ ($i<r$) of dimensions $h_i$, integers $c_i$ and positive integers $d_i$;
- an enumeration $\sigma$ of the pairs $(i,k)$ with $k<d_i$, so that $\sigma$ fixes the order of the expanded blocks;
- index bijections $e,e'$ onto `Fin N` and invertible matrices $g,g'$.

Assume:

1. $g$ conjugates $\phi$ to `blockFamily τ c d`, reindexed by $e$. This is the block-diagonal sum of the blocks $\tau_i|\cdot|^{c_i/2}\boxtimes S_{d_i}$, as in `BlockGammaStatement`.
2. $g'$ conjugates $\phi'$ to the block-diagonal sum, in the order $\sigma$ and reindexed by $e'$, of the blocks $\tau_i|\cdot|^{(c_i+d_i-1-2k)/2}\boxtimes S_1$.

The conclusion is that a single invertible $G$ satisfies $G\cdot\lambda_\phi(w)=\lambda_{\phi'}(w)\cdot G$ for every $w$ in the Weil group, where $\lambda$ is `artinLambda`.

The blocks enter only through `blockEntry`, which reads $\tau_i$ at $(w,1)$. So no hypothesis on the Deligne factor of $\tau_i$ is needed.

## Mathematical justification

The Library's entries `GlobalGL.arthurEntry d` of $S_d$ send $\mathrm{diag}(a,a^{-1})$ to the diagonal matrix with entries $a^{d-1-2m}$, $m<d$. At $(w,\mathrm{diag}(|w|^{1/2},|w|^{-1/2}))$, the block $\tau|\cdot|^{c/2}\boxtimes S_d$ is therefore the block-diagonal sum over $m<d$ of $\tau(w)\,|w|^{(c+d-1-2m)/2}$. The block $\tau|\cdot|^{(c+d-1-2m)/2}\boxtimes S_1$ takes the same value at the same point, because $S_1$ is trivial. The two block-diagonal matrices differ by the permutation of indices that $\sigma$ induces. So $G=g'^{-1}Pg$ works, with $P$ the permutation matrix.

In the source this is the identification of $\lambda_\phi$ for $\phi=\bigoplus_i\tau_i|\cdot|^{c_i/2}\boxtimes S_{d_i}$ with $\bigoplus_i\bigoplus_{k<d_i}\tau_i|\cdot|^{(c_i+d_i-1-2k)/2}$. This identification underlies the computation of gamma factors in Appendix A.1, and the comparison of a segment with its expansion in §§7.3–7.6.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`. See Appendix A.1, pp. 137–138, for gamma factors of parameters $\phi$ with conjugate $\lambda_\phi$.

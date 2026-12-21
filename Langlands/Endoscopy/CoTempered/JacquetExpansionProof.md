# Normalized factors across the first Jacquet step

`jacquetExpansion` proves [JacquetExpansionStatement](JacquetExpansion.md). Given the two tensor presentations in `ModelsA`, the common GL length and the prescribed change of tempered blocks, it constructs the factors in [JacquetGamma.Expansion](JacquetStepA.md). The key equality is that the decrease in total string length equals the total length of the ordinary segments removed. This lets one normalization account for the change of Weil epsilon value in both calculations.

## The changed Weil line

`Line.spectral` applies `WeilSpectrumStatement` with either trivial conjugation or the given quadratic lift. The spectrum $Z$ on the changed line lies on the unit circle and is closed under inversion with multiplicity. Irreducibility and the intertwiner criterion `Line.label` give multiplicity one for the eigenvalue $1$ if the GL and chain labels agree, and zero otherwise. In particular every eigenvalue is nonzero. With the residue cardinality $q>1$ and GL length $n$, `JacquetBlockStatement` applied to `SegmentZetaStatement` therefore gives the block comparison for `initialBlock` at $q,Z,n$.

## The three products

Let $d=2x+1$, $t=2y+1$, $m$ be the multiplicity at $d$, and $k=(t-d)/2$. The chain gives $m>0$, $d\ge 2$ and $t=d+2k$. By `InitialTensorStatement`, `Family.numerator` and `Family.denominator` express each normalized factor as a Weil epsilon value times a monodromy product. The presentations identify the residue cardinalities and spectra across ranks.

* `original_prod` uses `removedA_le` to split off $m-1$ strings of length $d$ and one of length $t$. When $d=t$ this removes exactly $m$ copies. Write $U$ for the monodromy numerator on the remaining multiset.
* `smaller_prod` uses the same $U$ and $m$ strings of length $d-2$. At $d=2$ the omitted blocks contribute the empty product $1$.
* `ordinary_prod` splits `extendA` into the smaller ordinary multiset, $m-1$ pairs of singles at doubled centers $\pm(d-1)$ and one pair of length $k+1$ at doubled centers $\pm(d-1+k)$. At $k=0$ the last pair still counts.

## A common normalization

The exponents in `scale_source` and `scale_ordinary` agree because

$$d(m-1)+t-(d-2)m=2(m+k)=2(m-1)+2(k+1).$$

By `exists_scale` choose $r(s)\ne 0$ with $\epsilon_X(s)=\epsilon_Y(s)r(s)^{2(m+k)}$. Multiply each segment factor `initialBlock` of length $l$ by $r(s)^l$ to obtain $P(c,l;s)$, and take the common factor to be

$$H(s)=\epsilon_Y(s)U(s)/r(s)^{(d-2)m}.$$

Write $A_l$ for `string P 0 l` and $B(c,l)$ for `pair P c l`. The former gains a power $l$ and the latter a power $2l$. The denominator of $H$ cancels in `scale_target`. Together the three scaling lemmas give the following pointwise identities for the normalized numerators and denominators.

$$N_X=H A_d^{m-1}A_t,\qquad N_Y=H A_{d-2}^m,\qquad
D_X=D_Y B(d-1,1)^{m-1}B(d-1+k,k+1).$$

For each positive length, `regular_scale` preserves nonvanishing on a punctured neighborhood of zero. In the centered string divided by its segment the two powers of $r$ cancel, so `segment_scale` preserves the `raw` quotient there. The roots require no continuity. The comparison stops before evaluation of the gamma quotient at zero.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §7.4, pp. 129–131 (`agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`). The two parameter changes on p. 129 give the multiplicative comparison on p. 130. The pointwise normalization above derives the separate factor identities from the tensor presentations using [JacquetGamma.scale](JacquetScaling.md).

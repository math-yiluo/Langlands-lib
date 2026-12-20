# The first Jacquet implication for (⋆)

`JacquetStepAStatement` is the conditional calculation of §7.4 at two marked summands. It uses `JacquetAscentStatement`, `InitialZetaStatement`, `RawZetaStatement` and `JacquetZetaStatement` as inputs. Write $X$ for the original data, $Y$ for the smaller data and $C$ for the string from Lemma 7.2.3(1)–(3) with (4a). Write $n=2\alpha+1$ for the fixed GL length, $d=2x+1$, $t=2y+1$, $k=y-x=(t-d)/2$, and $m$ for the multiplicity at $d$.

## Packet inputs

`JacquetDataA` identifies the common GL label and length, dimension function, marked residual member $\tau$ and residual generator. It requires positive lengths for the actual blocks of the source parameter, positive Weil dimension at $\rho_1$ and the common parity of all lengths over $\rho_1$. The tempered duals of the two inducing members belong to one derivative system satisfying the full derivative criterion. Their parameters and corrected character values must describe the two multisets and characters. Any successful ascending derivative of the original dual through length $t$ must give the specified smaller dual. This requirement does not assert nonvanishing.

For good type, `JacquetMark` on each side identifies the summand and its value on the ambient generator in the setting of Lemma 7.1.3, with the hypotheses `Setting.Inputs`. In the odd case with no original block over the GL label, the two possible highly non-tempered summands require an additional identification. Here a successful ascending derivative of the original **ambient** dual must give the chosen smaller ambient dual. For the other type, both ambient generators are trivial and equality of Weil labels requires a parity mismatch.

## Factor inputs

`JacquetGamma.Expansion` requires separate factorizations of the actual modified gamma factors entering `StarFactors.ratio`. Write $P(c,l)$ for the segment factor of length $l$ and center $c/2$ after tensoring with the conjugated GL parameter. The function `string` is

$$A(c,l)=\prod_{i=0}^{l-1}P(c+2i+1-l,1).$$

Use $B(c,l)=P(c,l)P(-c,l)$. With a common factor $U$, the two numerators and the original denominator have to satisfy

$$N_X=U A(0,d)^{m-1} A(0,t),\qquad N_Y=U A(0,d-2)^m,$$
$$D_X=D_Y B(d-1,1)^{m-1} B(d-1+k,k+1).$$

These are the block changes in §7.4 and the two twists centered at $\pm(x+y)/2$ in the ordinary parameter. The factor $A(0,0)$ is the empty product. All equalities of factors here are on a punctured neighborhood of zero. Each positive-length $P(c,l)$ must be nonzero there, and $A(c,l)/P(c,l)$ must have the spectral expansion `raw`, the product of `rawZetaTerm` over the GL weights translated by $c$ and a fixed unitary multiset closed under inversion. The spectral multiplicity of one detects equality of the Weil labels.

## Conclusions and scope

The assertion gives nonvanishing and identification of the ascending derivative, the formula `residualA`, the character `shifted` on its support, and strict decrease of the standard dimension of the inducing parameter. The ambient generator value changes by `jacquetSign`, and the modified gamma ratio changes by `jacquetProduct` on the punctured neighborhood. It follows that the scalar equation for $Y$ implies that for $X$. No equation at any other rank is a hypothesis.

Existence of the smaller marked summand, the actual embeddings and the representation-theoretic realizations of the packet and factor inputs are separate from this implication. In particular `JacquetDataA` alone does not identify the abstract derivative operator with a Jacquet functor on a local group.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`. See Lemmas 7.1.2–7.1.3, Lemma 7.2.3 p. 125, §7.4 pp. 129–131 and Corollary C.5.2 pp. 177–178. The separate inputs express the steps of this calculation with explicit identifications of the chosen summands.

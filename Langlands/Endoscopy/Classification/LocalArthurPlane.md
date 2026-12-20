# The Arthur plane for the split group SO₃

`LocalArthurPlaneStatement` specializes [the co-tempered application](LocalAubertRange.md) at a concrete parameter of standard degree two. This is a derived example of [Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), §§1.5–1.6 (pp. 20–22), §1.10 (pp. 29, 32–33), §5.1 (pp. 97–98) and §5.4 (pp. 102–103).

For a $p$-adic field with Weil group $W$, take the [plane](LocalPlane.md) on which $W$ and the Deligne group act trivially and the Arthur group acts by its standard representation. The parameter is co-tempered and non-tempered. The remaining statements concern any local system on $W$ with trivial split zero-dimensional orthogonal groups of points.

## The block and the two ordered splits

`ArthurShape` specifies one good block with dimensions $(1,2)$ and no paired part. Indeed the presentation detects non-temperedness by an Arthur dimension greater than one, already accounting for the entire degree. A solitary block cannot lie in the paired part. The Arthur element is the all-ones vector $z$. Both representatives $0,z$ map to zero in the full quotient, so all packet coefficients are one. Their ordered splits are different.

| Representative | Positive degree | Negative degree |
| --- | ---: | ---: |
| $0$ | 2 | 0 |
| $z$ | 0 | 2 |

`PlaneBlock` also applies after twisting on either side. At degree zero the block family is empty and the subgroup index is one, including at split $\mathrm O_0$. At degree two the index is the row index for the chosen group. The ambient index is one. This formulation leaves the positive-degree factor's group tag as supplied by the table. In particular the index is one for an odd special orthogonal tag.

## Signs and characters

`ArthurSigns` identifies the tempered source of every Aubert row at this key with the Deligne plane. The two infinitesimal weights form one pair under reversal, giving $\beta=-1$. The source pairing at the Arthur element is trivial, so `Star` is equivalent to sign $-1$ at each source occurrence.

Write $R_P(f)$ for `rawTrace`, the sum over packet occurrences of their character evaluations, and $i_+,i_-$ for the subgroup indices at the chosen ordered factors. `ArthurTrace` states, for the respective matching tests,

$$\widetilde\Theta(\tilde f)=R_P(h),\qquad
R_P(f)=\big(i_+^{-1}R_{P_+}(t_+)\big)\big(i_-^{-1}R_{P_-}(t_-)\big).$$

The full ambient test needs no component restriction on $\mathrm{SO}_3$. The statement gives these equations directly from `PointCharacter`, and also under the virtual transfer hypotheses. In the latter application `DeligneTwist` supplies factor closure. The family must be assigned, satisfy `Star` and `Virtual`, and obey the two point transfer comparisons and the twisted normalization for $T$. The tempered input may be given directly, obtained from the packet input with its supplement, or supplied by `Below` and `Early` at degree two. The conclusions include the prescribed pairing, multiplicity freedom, the point character relations and $\widetilde\Theta=-T$. They remain conditional on the local realization and do not assert existence of a matching pair of tests.

# A kernel test at the common spanning level

The [single trace sum](ProperKernelTest.md) tests descent in the local intertwining problem of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin (arXiv:2410.13504v3, §1.10, pp. 29–31). We show here that the [common level](ProperLevel.md) for a pair of presentations already suffices. For any `C : R.ProperLevel p q`, let $L$ be its level. Under `R.ActionLaws q`, `ActionLaws.descent_at_level` proves

$$
  R.\mathrm{Descent}(q)\quad\Longleftrightarrow\quad
  \Delta_q(\mathbf 1_L/\operatorname{vol}(L))=0.
$$

No further shrinking is needed. This implication uses the spanning property of the level, which is an additional condition on $L$.

First consider a smooth admissible representation $\rho$ and an endomorphism $T$ commuting with it. If $T$ fixes every $L$-fixed vector, it is invisible to twisted traces on right $L$-invariant tests. Indeed the action $P$ of the mass-one indicator projects onto those vectors and commutes with $T$. Right invariance gives $\rho(f)P=\rho(f)$ by convolution, so $\rho(f)T=\rho(f)PT=\rho(f)$. Taking the finite-rank trace proves `twist_of_fixed`.

For a finite family with commuting actions $\tau_j$ of a second group and a finite subset $s$ of that group, `involutionDefect` sums the differences between the twists at $1$ and at $h\in s$ over all family members. When each $h^2=1$, the [fixed-space trace criterion](ProperInvolutionTrace.md) makes vanishing on the indicator imply that each tested twist fixes the full fixed space. By the preceding calculation the distribution then vanishes on every right $L$-invariant test.

Apply this to the residual occurrences and the kernel checks, cancelling the common inverse component index. In particular $\Delta_q$ vanishes on all left cosets $aL$. It is a linear combination of the kernel coordinates of the joint evaluation map, so the level basis on side zero extends vanishing to every test on that side. This includes every compact open subgroup indicator inside the identity subgroup. The indicator criterion gives descent. Conversely descent makes the distribution zero.

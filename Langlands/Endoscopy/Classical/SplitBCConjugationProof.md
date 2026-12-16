# Diagonal conjugation on the pinned roots of split Sp and odd SO

`Langlands.Endoscopy.SplitBC.conjugation` proves
[`ConjugationStatement`](SplitBCStatement.md#root-groups-and-whittaker-restriction)
for every characteristic-zero field $F$. For $t\in(F^\times)^n$, let $D$ be
`diagonal b t`. For every simple root $i$ and every $x\in F$ the identity is

$$D x_i(x) D^{-1}=x_i(\alpha_i(t)x).$$

Here $x_i$ is `rootMatrix b i` and $\alpha_i$ is `simpleRoot b i`.
At rank zero there is no simple root to check.

## Weights of the two matrix units

Use one-based indices and let $\bar j=d+1-j$ in dimension $d$. Write
$w_j$ for the $j$-th diagonal entry of $D$. The definition of `weight`
puts $t_1,\ldots,t_n$ first and their inverses in reverse order last.
The odd middle entry is $1$. Thus `weight_rev` gives $w_{\bar j}=w_j^{-1}$.
The lemma `weight_row_div_weight_nextCol` computes $w_i/w_{i+1}$.
For $i<n$ the quotient is $t_i/t_{i+1}$. For $i=n$ the next coordinate
is the partner of $n$ in Sp and the middle coordinate in odd SO, giving
$t_n^2$ and $t_n$ respectively. These are exactly the values of $\alpha_i$.

For a matrix unit $E_{rc}$ and $a=w_r/w_c$, the equality
$D E_{rc}=(a E_{rc})D$ reduces at $(r,c)$ to $w_r=a w_c$. All other
entries vanish. The reflected unit $E_{\bar c,\bar r}$ has the same ratio
because $w_c^{-1}/w_r^{-1}=w_r/w_c$. Take $(r,c)=(i,i+1)$. At the last
symplectic root the pinned `rootVector` $X_i$ is just $E_{rc}$. At every
other root we subtract the reflected unit, so we subtract the corresponding
equations. In both cases `diagonal_semiconj_rootVector` gives
$DX_i=(\alpha_i(t)X_i)D$.

## Passing to the root polynomial

In Lean, `SemiconjBy D A B` expresses $DA=BD$. Put $Y=xX_i$ and
$Z=(\alpha_i(t)x)X_i$. Scalar multiplication gives $DY=ZD$, and applying
this equation twice gives $DY^2=Z^2D$. Combining the identity, linear and
quadratic terms gives

$$D\left(I+Y+\tfrac12 Y^2\right)=\left(I+Z+\tfrac12 Z^2\right)D.$$

By [`rootMatrix_expansion`](SplitBCRootProof.md#the-quadratic-term-and-the-addition-law)
the two polynomials are $x_i(x)$ and $x_i(\alpha_i(t)x)$. In particular,
the last odd orthogonal root has $X_n^2=-E_{n,n+2}$, so its quadratic
entry becomes $-(t_n x)^2/2$. Right multiplication by the inverse of the
given general linear matrix $D$ finishes the proof.

The [matrix conventions](SplitBC.md#pinning-and-character) come from Atobe,
Gan, Ichino, Kaletha, Mínguez and Shin, Appendix A.3, pp. 140–141,
`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
The argument derives the conjugation formula directly from their diagonal
tori, simple roots and root vectors, without local field structure.

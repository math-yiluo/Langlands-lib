# The reduced word formula for the classical matrices

`Langlands.Endoscopy.ClassicalTits.PinnedMatrixStatement` identifies the
[monomial formula](TitsMatrix.md) with the Langlands–Shelstad representative
in split coordinates. It states both existence of a reduced expression for
the connected part and equality for **every** such expression, over any
characteristic-zero field. It concerns the standard splitting and the
specific choice of the middle swap in AGIKMS A.3.

## Pinned simple roots

Write $\bar i$ for reflection in the antidiagonal. `Simple` lists the
following generators. Each adjacent transposition exchanges $i,j=i+1$.
A terminal reflection changes the last sign. The fork reflection exchanges
the last two indices and changes both signs.

| Generator | Root | Positive vector $X$ |
|---|---|---|
| Adjacent in A | $e_i-e_j$ | $E_{ij}$ |
| Other adjacent | $e_i-e_j$ | $E_{ij}-E_{\bar j\bar i}$ |
| Terminal in B, middle index $c$ | $e_i$ | $E_{ic}-E_{c\bar i}$ |
| Terminal in C | $2e_i$ | $E_{i\bar i}$ |
| Fork in D | $e_i+e_j$ | $E_{i\bar j}-E_{j\bar i}$ |

These are `Simple.vector`. To see the normalization of `Simple.opposite`,
each matrix unit contributes its row diagonal minus its column diagonal
to $[X,X^t]$. The mixed terms vanish. In type B at the short simple root
the middle terms cancel, leaving $E_{ii}-E_{\bar i\bar i}$. Twice this is
the differential of $2e_i$, so $Y=2X^t$ there. All other rows give their
coroot differential with $Y=X^t$. The matrices have cube zero, so
$u(X)=1+X+X^2/2$ is the exponential. `Simple.pinned` is $u(X)u(-Y)u(X)$,
with the sign giving the upper-right entry $1$ in the standard rank-one
$\mathrm{SL}_2$.

## Component and word conventions

For the full even orthogonal group, each flip exchanges the two members
of one hyperbolic pair, and permuting whole pairs has positive determinant.
Thus the odd-flip case is precisely the outer case. There `swapLast`
acts on the last coordinate by negation and `componentMatrix` is the
middle swap $\epsilon$ of the split basis. `connectedPart` represents
$w\epsilon^{-1}$, since $\epsilon$ is an involution. In all other cases
the component matrix is the identity and the connected part is $w$.
This includes rank zero. In even dimension two there is no simple root
and the middle swap alone realizes the outer action.

`word` multiplies the reflections in list order, acting from the rightmost
letter first. `Reduced` means minimal list length among words with the same
action. If $s_1\dots s_l$ is any such shortest word for the connected part,
the statement says

$$N(w)=n(s_1)\cdots n(s_l)\,\mathrm{componentMatrix}(w).$$

This imposes the actual pinned product, including its scalar entries.
Passage from a relative Weyl class to the Borel-preserving action on the
torus and identification of rational points are separate issues.

## Sources

* Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
  and co-tempered A-packets of classical groups*, `agikms-2410-13504-v3-pdf`,
  SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`,
  §1.7 pp. 23–24 and A.3 pp. 140–142.
* Langlands and Shelstad, *On the definition of transfer factors*,
  `langlands-shelstad-1987-definition-transfer-factors`, SHA-256
  `ddfa14d0ec1b2acb75b1d27b96f50da9436351c9141937f6106774d9db38bea1`,
  §2.1, p. 8 of the retained PDF, definition of $n(\alpha)$ and $n(\omega)$.

# Symplectic fixed points of the pinned automorphism

For positive even $n$ put $J_{i,n-1-i}=(-1)^i$ with indices starting at
zero, and put all other entries equal to zero. This is $\widetilde J$ of
Arthur, *The Endoscopic Classification of Representations*, (1.2.1)
printed p. 9. The Library's
[`signedAntidiagonal` and `twist`](../../Shimura/Unitary/KottwitzDualGroup.md)
use precisely this matrix and the formula
$\theta(g)=J\,{}^tg^{-1}J^{-1}$.

`EvenGLFixedStatement` asks for connectedness of $GL_n(\mathbb C)$ in its
usual complex topology, the identity
\[
 GL_n(\mathbb C)^\theta
 =\{g:gJ\,{}^tg=J\}=\texttt{pinnedSymplectic}(n),
\]
connectedness of this set and the equality of its centralizer in
$GL_n(\mathbb C)$ with the scalar subgroup. The matrix identity follows by
multiplying the fixed point equation on the right by $J\,{}^tg$.
The form is alternating and nondegenerate, so this is the symplectic
case of §1.2 pp. 9–10, in the basis for the pinned involution. The
centralizer assertion expresses scalarity of the commutant of the
standard symplectic representation.

The groups enter Arthur's twisted formula following (3.2.6), printed
p. 137, $\widetilde\iota(n,H)=\tfrac12
|\overline{Z(\widehat H)^{\Gamma_F}}|^{-1}|\widetilde{\operatorname{Out}}_n(H)|^{-1}$.
This statement isolates its matrix geometry.

## Source

- `arthur-2013-endoscopic-classification`, §1.2, printed pp. 9–12, (1.2.1), §3.2, printed pp. 133, 135–137, (3.2.2) and (3.2.4)–(3.2.6), SHA-256
  `a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`.

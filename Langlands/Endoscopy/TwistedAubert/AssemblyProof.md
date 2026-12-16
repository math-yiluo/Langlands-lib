# Signed transport commutes with the cut differential

`Langlands.Endoscopy.TwistedAubert.assembly` proves `AssemblyStatement` of
[GLChain](GLChain.md). Write $a$ for `roots n`, $as$ for `reflect s` and
$\phi_{t,s}$ for the transition of a complex cut diagram $B$ along $t\subseteq s$.
Suppose the linear equivalences $u_s:B(as)\to B(s)$ satisfy
$u_s\phi_{at,as}=\phi_{t,s}u_t$. With $\lambda_s$ denoting `orientationSign (roots n) s`,
`signedDegree` acts by
\[
 (L_kx)_s=\lambda_{as}\,u_s(x_{as}),\qquad |s|=k.
\]
The factor belongs to the source $as$ even when $as\ne s$. The proof derives
$L_{k+1}d_k=d_kL_k$ directly from the unsigned squares and the
[orientation identity](../../Representation/Aubert/Twisted/OrientationProof.md).
It applies to any such diagram and leaves verification of the unsigned
squares for particular representations to the application.

## Comparing one insertion

The [cut differential](../../Representation/Aubert/SignedCutComplex.md)
extends a family by zero, sums the signed insertions and restricts to the
next degree. Since $|as|=|s|$, `extend_signedDegree` gives the same formula
for transport on the extended family. Outside degree $k$ both sides vanish.

Fix $|s|=k+1$. By linearity and `Fintype.sum_equiv`, we can pair the term
indexed by $i$ in $(d_k L_k x)_s$ with the term indexed by $a(i)$ in
$(L_{k+1}d_k x)_s$. Both vanish if $i\notin s$, since then $a(i)\notin as$.
Otherwise put $t=s\setminus\{i\}$ and write $c_s(i)$ for `CutComplex.sign s i`.
The paired terms are respectively
\[
 c_s(i)\lambda_{at}\,\phi_{t,s}u_t(x_{at})
 \quad\text{and}\quad
 \lambda_{as}c_{as}(a(i))\,u_s\phi_{at,as}(x_{at}).
\]
Indeed $as\setminus\{a(i)\}=at$ by `Finset.map_erase`. Lean uses
`Diagram.map_apply_congr` to identify the two descriptions of the source
of the transition into $B(as)$, since its domain depends on the cut set.
The unsigned square now identifies the vectors. Applying
`orientationSign_mul_sign` at $as$ and $a(i)$ gives
\[
 \lambda_{as}c_{as}(a(i))=c_s(i)\lambda_{at},
\]
because reversal twice fixes $i$ and, by `reflect_twice`, fixes $s$.
Thus the paired terms agree, giving the equality in every component.

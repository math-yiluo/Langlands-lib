# The dual cohomology class for compact binary endoscopy

Kaletha, *On the local Langlands conjectures for disconnected groups*, §4.8 and §4.10, in particular the construction of $A_0$ preceding (4.10.1), gives the dual invariant for the absolute factor (`kaletha-disconnected-2210-02519-v2`). This module specializes that construction to the compact real binary group. The bijections below are deductions in this special case.

## The two-term complex

In a coordinate on the dual torus $D=\mathbb C^\times$, both the outer automorphism $b$ and the action of $j\in W_{\mathbb R}$ are inversion. The complex subgroup acts trivially. Thus $1-b$ is squaring. The group `CompactBinary.Dual.cycles` consists of pairs $(c,s)$ with
$$
c(wv)=c(w)w(c(v)),\qquad c(w)^2s=w(s).
$$
The group `H1` divides out the boundaries $(w\mapsto w(g)/g,g^2)$. These formulas use the convention for the two-term complex, so the first coordinate of the spectral cycle is $a_S^{-1}$.

The module verifies the subgroup and boundary laws and proves automatic continuity. On the complex subgroup the second relation forces the square of the cocycle value to be one. Taking a square root in that subgroup and using the first relation shows the value is one. The two Weil cosets then give the whole cocycle by parity. At $j$ the second relation implies $(c(j)s)^2=1$. This value is one on boundaries, giving a homomorphism `sign` on the quotient.

The fixed group `fixed` of $b$ is the kernel of squaring. The module proves that it consists of $1,-1$ and has trivial identity component in the complex topology, since it is a finite Hausdorff space. As the torus is abelian, the action of $s\rtimes b$ on it is independent of $s$.

## From a section to the dual class

Fix a real Weil section $\phi$ with discriminant $\chi(j)=-1$ and a multiplicative chart $e:D\simeq\widehat G$. The underlying split coordinates for the L-group compare $\phi(w)$ with the canonical splitting $1\rtimes w$. Their discrepancy `discrepancy` is $a_S(w)=e^{-1}(\phi(w)_{\rm left})$. The lemma `act_chart` identifies the two Weil actions, so the section law gives the cocycle law.

`Outer` consists of the connected coordinates $t$ such that $t\rtimes b$ centralizes the section. `outer_exists` decomposes any element in the negative component of the full orthogonal centralizer uniquely this way, using `assemble_bijective` and `orthogonalSection`. Applying the inverse chart to the intertwining equation proves that $(a_S^{-1},e^{-1}(t))$ lies in `cycles`. Its class `aZero` has sign $a_S(j)^{-1}e^{-1}(t)$.

## Statement

`CompactBinaryDualStatement` asserts that `sign` is bijective and, for every stable section as above, `aZero` is a bijection from `Outer` to `H1`. For every $h$ conjugating the section to the canonical splitting it also asserts
$$
e(\operatorname{sign}(A_0))=h\,t\,b(h^{-1}).
$$
The last expression is the connected coordinate after conjugating the outer element by $h$. The statement concerns the classes themselves. Evaluating the cohomological pairing with the geometric invariant is a separate step.

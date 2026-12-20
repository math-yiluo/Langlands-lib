# An anisotropic maximal torus and the centralizer of a regular image in SL₂

`Langlands.Endoscopy.EllipticSL2.SchemeStatement` concerns a field $F$ of
characteristic zero in any universe and a nonsquare $d\in F$. Put
$E=F[\eta]/(\eta^2-d)$. The [matrix morphism](Scheme.md) $i$ from the
Weil norm kernel $T$ of $E/F$ to $G=\mathrm{SL}_2$ sends $a+b\eta$ to
$\left(\begin{smallmatrix}a&b\\db&a\end{smallmatrix}\right)$.

The first three assertions say that $i$ is a closed immersion
(`IsClosedSubgroup`), that $T$ has split rank zero (`IsAnisotropic`), and
that $i$ exhibits $T$ as a maximal torus (`IsMaximalTorus`). The last
predicate includes torus status and requires that any factorization through
another closed torus induce an isomorphism to that torus.

For every $z=a+b\eta\in E^\times$ of norm one with $b\ne0$, the fourth
assertion is the equality of subgroup functors

$$
 \operatorname{range}(i)=Z_G(\mathrm{rationalSection}(d,z)).
$$

On each relative test $X$ the left side consists of composites with $i$.
The right side, `pointCentralizer`, consists of points commuting with the
pullback to $X$ of the indicated section. The quantifier over tests includes
nonreduced schemes. A scalar section with $b=0$ is excluded since its
centralizer is all of $G$.

The field description and matrix convention are from T. Kaletha,
*Lectures on the Stable Trace Formula with Emphasis on SL₂*, §2.2, pp. 52–54,
especially (2.2.1) on p. 53, and the description of the regular elliptic
centralizer at the start of §2.3 on p. 54 (`singapore-endoscopy-beyond-2024`,
PDF pp. 65–67, SHA-256
`4ecb5b7137ac4cb5ed7d544e3801c69232653837252c2787a475e8cf70096951`).
The statement isolates the algebraic comparison over characteristic-zero
fields without arithmetic or topological hypotheses. The scheme formulation
comes from the [test-ring commutant calculation](Regular.md), since an
invertible $b$ stays invertible in every ring of test functions, and from
the finite separable norm-kernel description of the torus. This module
states the comparison and contains no proof.

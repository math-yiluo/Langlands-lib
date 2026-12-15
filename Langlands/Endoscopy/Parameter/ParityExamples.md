# Parity on a line and on the standard plane

These examples check the [classical sign and determinant predicates](ConjugateDuality.md) directly with bilinear forms. They are elementary specializations of the definitions and do not use the matrix comparison statement.

## A unitary line

`lineRepresentation` sends $g$ to the one by one scalar matrix of $\chi(g)$. If $\chi(c(g))=\chi(g)^{-1}$ and $\chi(d)=1$, the Gram matrix $(1)$ gives a nondegenerate invariant form. Indeed the two factors cancel in $B(x,y)=xy$ and $\rho(d)$ is the identity. This gives the sign $+1$ required by `ForUnitary` at $n=1$.

For a concrete example take $\Gamma=\mathbb C^\times$, $c(z)=z^{-1}$ and $d=-1$ (`inversionData`). Inversion fixes $d$ and squares to the identity, which is conjugation by $d^{-1}$ here. The character $z\mapsto z^2$ satisfies both conditions and has nontrivial determinant as a line representation. This is an algebraic example for the abstract lift data, with no identification of this inversion action with Galois action on a local Weil group.

## The symplectic plane

`planeAlternatingForm` has Gram matrix $\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)$ of determinant one. Expanding the sums in the associated form gives
$$B(x,y)=x_0y_1-x_1y_0.$$
The standard inclusion of $\mathrm{SL}_2(\mathbb C)$ in $\mathrm{GL}_2(\mathbb C)$ satisfies `ForOddSO 1`. The calculation expands $B(gx,gy)=\det(g)B(x,y)$ in coordinates and uses $\det(g)=1$ for both invariance and the determinant condition. Interchanging the two arguments changes the sign, as required in the untwisted case.

Finally the trivial representation on the plane has both parities for any source group with untwisted data. The identity Gram matrix gives the symmetric dot product and the preceding alternating form gives the other sign. Both are nondegenerate, and invariance follows from the trivial action.

## Sources of the conditions

* Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, `agikms-2410-13504-v3-pdf`, §1.5 pp. 19–20, dimensions, signs and determinants for the unitary and odd special orthogonal rows. PDF SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
* Mok, `mok-1206-0882-v5`, §2.2 pp. 11–12 (2.2.4)–(2.2.6), bilinear forms and parity. PDF SHA-256 `48be19203a9dc55ffc6df58f68e391490c8411afb0af6d72aa7edb8c5d6136df`.

# Induction and the pure grade of the unitary quotient

Let $H\subset\Gamma$ have index two. This applies to the Weil group or to
a parameter group with the same quadratic quotient. A `Unitary.Cocycle`
has three coordinates $g,m,u$. The product law is the one for the Levi
with the diagram action from `ReflectionUnitary`. When the first element
lies outside $H$, it exchanges the outer coordinates of the second and
acts by $m\mapsto H_0 m^{-t}H_0^{-1}$ on its middle coordinate, with $H_0$
the matrix of the residual form. Write $\epsilon$ for the symmetry sign
of this form.

`dualRep` composes the contragredient on the actual quotient with these
parameters. It uses the inverse Levi conjugation and, off $H$, the diagram
involution on the Lie algebra. The two stability hypotheses say that these
operations preserve the residual refinement. The generator intertwining
theorems and the cocycle relations prove the action law.

## Mixed grade

In `mixed`, $h\in H$ acts on rectangular matrices by
$P\mapsto g(h)P m(h)^{-1}$. The induction space `Representation.coindV`
consists of functions with $f(hx)=h\cdot f(x)$, acted on by right
translation. The index is finite, so the support modulo $H$ is finite.
For $p=(P,S,Z)$ the map to this space takes $x$ to the first mixed
coordinate of $x\cdot p$. Evaluation at $1$ and any $t\notin H$ gives
$P$ and $g(t)S m(t)^{-1}$. This recovers both coordinates, and `coind_ext`
shows that these values determine every equivariant function. For equal
fields `trivialInd` and `trivialInd_action` identify induction along the
identity with the original action by evaluation at $1$.

## Pure grade

Change $Z$ to $Y=Zg(t)^t$. The cocycle law shows that the action on $Y$
uses only $g|_H$, the representative $t$, and $\delta=-\epsilon$. In
`asai` the formulas are

$$
 Y\longmapsto
 \begin{cases}
 g(x)Yg(txt^{-1})^t & x\in H,\\
 g(xt^{-1})(\delta Y^t)g(tx)^t & x\notin H.
 \end{cases}
$$

These are the two tensor coordinates indexed by $1,t$ with signed
permutation of the factors. `pureRep` proves the representation laws by
transport from the full action. `split_action` identifies the two factors
together on the quotient. Neither the formula for $Y$ nor the induction
construction uses the middle refinement.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
The computations derive the factor identifications in §2.2 pp. 39–40 for
the quotient of §1.7 p. 25, using the diagram conventions of A.3 pp. 140–141
and A.5 pp. 147–148. The coset evaluation proof is internal.

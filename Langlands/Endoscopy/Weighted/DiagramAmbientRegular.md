# The ambient regularity test for the Lie parameter

The final regularity check in Waldspurger, *À propos du lemme fondamental
pondéré tordu*, §5.3, p. 151, tests the barred Lie point against every
root of the ambient connected centralizer.

The root description used here is that of Waldspurger, *Endoscopie
tordue*, manuscript p. 27, and its application to the local
decomposition in §3.8, p. 36. The inputs $\epsilon,\gamma$ are the
values of characters on the quotient torus in the diagram. They are
written as additive maps to the additive type of the group $K^\times$.
For an original root $\alpha$, `IsDiagramNorm` specifies the
character $\chi$ pulling back to the sum of the roots in its orbit.
The period used is the least positive period of $\alpha$ under the
twist. This sum annihilates the saturated kernel of the quotient on
cocharacters, so the character exists uniquely.

The exceptional value $c_\alpha$ is $-1$ for type three and $1$
otherwise. Type three means that the restriction of $\alpha$ to the
connected fixed torus is twice another restricted root.
`HasDiagramCentralizerRoots` says exactly that the roots of the
barred ambient group are the restrictions with
$\chi(\epsilon)=c_\alpha$. `DiagramGroupRegular` excludes
$\chi(\gamma)=c_\alpha$ for every original root.

`DiagramAmbientRegularStatement` includes uniqueness and existence
of the norm characters. For a splitting over a characteristic-zero
field it assumes the two root tests above and the character identity
\[
 \chi(\gamma)=\chi(\epsilon)\exp(X(\chi))
\]
on the first torus, with $\exp(0)=1$. No other property of the
function is required. It asserts regularity of the first Lie point,
the barred endoscopic point and the barred ambient point with any
ambient central coordinate. Indeed, on the fixed torus the sum of the
orbit is the restriction times the orbit size. A zero root value on
the ambient point would give $X(\chi)=0$ and hence equality of the
two character values at the exceptional value. The other tests follow
from the root comparisons in `DiagramAmbient`. This calculation takes
the toral description of the group elements as input.

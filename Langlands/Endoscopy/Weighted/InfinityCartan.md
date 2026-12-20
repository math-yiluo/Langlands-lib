# The split Cartan value at infinity

C. Halleck-Dubé, *The weighted fundamental lemma for non-split groups*,
arXiv:2611.26750v1, §§16.6.1–16.6.3, pp. 168–169, uses a split point at
infinity and prescribes a Chevalley value there before applying Lemma 16.25.
After choosing a trivialization of the twisting line, the input to this
prescription is a Cartan point over the constants regular for the ambient
roots. `InfinityCartan D k` records this input in character coordinates.
It does not include a curve, a global section or a transversality conclusion.

`evaluate` sends a cocharacter tensor $a\otimes y$ to the functional
$x\mapsto a\langle x,y\rangle$. Tensor induction identifies evaluation
on each root with its differential. Thus `ofSplit` turns avoidance in
`RegularSplitCartan` into regularity of a `ToralPoint`.

For a finite field, `nonempty` assumes that the Weyl order is a unit and
that the field has more elements than the number of roots. In the presence
of a root, its reflection has order two, so two is a unit. The hyperplane
avoidance theorem now applies. With no roots the zero point suffices.
`paired` assumes `CommonAction.GoodAt` and the size bound on the first
side. The integral comparison at the characteristic supplies units for
transport. Corresponding root lines have the same vanishing condition
under transport, so regularity holds on both sides. The empty case uses
two zero points and the matching of root lines.

The sufficient bound need not be sharp. For the four forms $2x,2y,x+y,x-y$
of split type $C_2$ in odd characteristic, `cTwo_iff` proves the exact
condition $\#k>3$. A regular pair supplies four distinct elements
$-x,x,y,0$. Conversely take $x=1$ and choose $y$ outside $\{0,1,-1\}$.
`cTwo_three` specializes the obstruction to $\mathbf F_3$ and checks that
three does not divide eight and each form is individually nonzero.
This obstructs that choice of split infinity input over the small field.
It gives no counterexample to either local identity.

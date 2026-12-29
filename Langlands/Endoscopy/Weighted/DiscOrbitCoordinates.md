# Disc coordinates for the Higgs fibre

`Ngo.Hitchin.DiscProduct.orbitPresentation` specializes `LoopPresentation`
to the product construction of `DiscLoopProduct`. Use a smooth separated
curve over a perfect field, a test algebra, a finite set of closed points
with disc coordinates, and a parameter $a$. The acting group $G$ on the
curve and the commutative group $J$ on the characteristic base are affine,
flat and locally of finite presentation over their respective bases. The
characteristic map $\chi$ is invariant and affine. Fix a reference object
in the fibre over $a$, integral frames at the discs, and a stabilizer
evaluation for $J$ giving a gerbe presentation on an open $O$. There is
an open in the characteristic base whose inverse image lies in $O$ and
which contains the image of $a$ away from the marked points. Assume that
every torsor for $J_a$ on each punctured disc has a section.

The local coordinate is a tuple $x$ of Springer points in the chosen
frames. The global coordinate is a $J_a$-torsor $B$. Essential surjectivity
in `loopPresentation` shows that gluing $x$ and twisting by $B$ covers the
Higgs fibre up to isomorphism. By `loopArrowsEquiv`, an arrow to the pair
$(y,D)$ amounts to a Picard loop tuple $z$ taking $x$ to $y$ and an
isomorphism
$$
  \operatorname{loopGlue}(z)\simeq D^{-1}\otimes B .
$$
Here the product is the contracted product of torsors. Thus the condition
for a change over $z$ is $D\otimes\operatorname{loopGlue}(z)\simeq B$ by
`compare_difference_iff`, as recorded in `orbit_change_iff`.

`isoSections` applies to two torsors for any commutative affine flat group
scheme locally of finite presentation over a scheme. Given one isomorphism
from the first torsor to the second, compose with its inverse to obtain
endomorphisms of the first. Translation by its inverse torsor is an
equivalence, and evaluation identifies the translated torsor with the
trivial one. Endomorphisms of that torsor correspond to sections of the
group by `trivializationEquiv`. Applied to the displayed comparison,
`orbitChangeSections` therefore identifies the full set of changes over
$z$ with global sections of $J_a$ once one such change has been chosen.

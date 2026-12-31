# Lifting local translators through the lattice quotient

The first quotient in the proof of Ngô, *Le lemme fondamental pour les
algèbres de Lie*, Proposition 4.15.1, p. 85, uses a lattice acting freely on
the local Springer factors. This module gives the corresponding calculation
of arrows for a fixed test scheme $T$ where the quotient maps on points are
surjective and have the specified fibres.

For `ResidualProduct.LocalQuotient` let $L$ act on $A$. There are a
surjective homomorphism $p:L\to D(T)$ and an equivariant surjection
$q:A\to Y(T)$, with $D,Y$ the local residual group and space. Assume
$\ker p$ acts freely on $A$ and transitively in each fibre of $q$.
`transporters` proves that $p$ induces a bijection
$$
 \{l\mid l x=y\}\longrightarrow\{d\mid d q(x)=q(y)\}.
$$
Indeed two lifts differ by a kernel element fixing $y$. Conversely lift
$d$ arbitrarily and then translate its image of $x$ to $y$ by a kernel
element. `labels` keeps the frame equation for each such translator. If the
product group is flat and locally of finite presentation, `arrows` uses
`ResidualPoints` to turn the result into an equivalence with the arrows in
the fppf quotient.

The [local Picard action](../../Endoscopy/Weighted/DiscLoopMark.md) uses
`loopGroup` for the product of the local commutative groups on framed torsor
classes. `loopAction` applies the multiplication and unit laws of
`DiscLoop.sectionAction` in each coordinate for the actual `loopSmul`.
`LoopQuotient` specializes the hypotheses to `LoopPicard` acting on
`LoopSpringer`. By `LoopQuotient.quotientArrows` the arrows between the
pairs represented by $(x,z)$ and $(y,z')$ are indexed by the original
translators $l$ with $lx=y$ together with $m$ satisfying
$i(m)z=z'g(p(l))$. Here $g$ and $i$ denote the gluing and frame
homomorphisms of `ResidualProduct`. The construction assumes the local
quotient data and does not assert lattice existence, representability, or
compatibility of the given gluing homomorphism with torsor gluing.

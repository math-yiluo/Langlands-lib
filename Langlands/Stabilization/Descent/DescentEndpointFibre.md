# The chamber average from equality on the germ pairs

`DescentEndpointFibreStatement` states a conditional comparison at one
stable parameter $x$. It follows the normalization of MW VII.5.1,
pp. 812–813, the transfer sum of VII.5.8–9, pp. 828–833, and the evaluation
of VII.8.3–4, pp. 916–922. As in `DescentReciprocal`, the source component
order in VII.3.2, p. 789, is reconciled with the reciprocal on p. 830 by
an explicit adjustment.

`Compared E L x` assumes continuous Weyl actions and finite eligible
classes. At every normalized pair $p$ above $x$ and every test $f$ it
requires the geometry and arithmetic of `DescentCorrection` and
`DescentEndpoint.Rows` for equality of evaluations. The local data may
depend on the test. Neither the chamber system nor the torus presentation
changes with it. `FibreInputs` lists the chamber, refinement, arithmetic,
component and scalar comparison lemmas and the adjusted sum used here.

For each triple $t$ the zero test suffices to read the component diagram
and projection from the covering data at $h=\pi(t)$. `DescentXiStatement`
identifies `order L p t` with the number of fixed components at the actual
child parameter. For an arbitrary test, the adjusted sum divides each
contribution by the square of that order. Evaluating the resulting local
sum with the inverse target weight gives the invariant coefficient
$A=(E.P.\mathrm{data}\ E.i).\mathrm{invariant}(x)$, including the empty
sum if there is no rational lift. Thus the original refined distribution
at $p$ equals $A+\mathrm{excess}(L,p)$.

In the reciprocal expansion the same child is scaled by that same inverse
square. Applying the chamber count to these scaled terms gives the
average over the finite nonempty fibre $S$ of $x$,

$$
  \operatorname{expansion}^{-}(x)
    = |S|^{-1}\sum_{p\in S}
         (\operatorname{refined}(p)-\operatorname{excess}(L,p)) = A.
$$

This is the equality used in triangular descent on the support locus.
There is no hypothesis of strict cost, even for the zero test, and no
assertion that the unadjusted excess vanishes.

# A common factor for every outward crossing of one wall

`ChamberScalar.one_wall` constructs a single phase polynomial for all
adjacent moves $P\to Q$ gaining the chosen root $\beta$ when it is absent
from the base. The square of the polynomial times $b_Q/b_P$ is a torus
unit. If there are no such moves the constant polynomial one suffices.

First, for chambers with the same membership of $\beta$, their scalar
ratio is transverse to the restricted root of $\beta$. Induct on the
number of positive roots of the target absent from the source, using
`RationalChambers.last_crossing`. The penultimate chamber agrees on
$\beta$ by betweenness. A nonzero lattice vector on the final normal
line cannot lie on the restricted root line of $\beta$, since a nonzero
multiple of the normal must change sign. Thus `Wall.transverse_phase`
applies at the last crossing and multiplication completes the induction.

Choose a generator of the lattice on the restricted line. Each crossing
that gains $\beta$ admits this generator, since the restricted root is
a positive multiple of the normal pointing into the target chamber.
Pick one such crossing $T\to U$. The base scalar is constant, so $b_T$
is transverse. Now $b_U/b_T$ has constant phase and multiplying it by
$b_T$ yields a scalar bounded away from zero. `PhaseQuotient.clear`
therefore supplies the desired polynomial for this crossing.

For another crossing $P\to Q$ gaining the same root, the quotient
$(b_Q/b_P)/(b_U/b_T)$ also equals $(b_Q/b_U)(b_T/b_P)$. The former
expression depends on the chosen phase and the latter is transverse by
the same-side result. `PhaseQuotient.of_transverse` shows the quotient
is a torus unit, so the same polynomial works again.

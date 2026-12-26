# Twisted filtrations by restriction of exponential coordinates

`exponentialFiltration` proves
[`ExponentialFiltrationStatement`](ExponentialFiltration.md) at its full
universe generality. It combines `chartContraction`
([ChartContractionProof](ChartContractionProof.md)), `exponentialBounds`
([ExponentialBoundsProof](ExponentialBoundsProof.md)), `twistedDuality`
([TwistedDualityProof](TwistedDualityProof.md)), `exponentialCoordinates`
([ExponentialCoordinatesProof](ExponentialCoordinatesProof.md)) and
`twistedFiltration` ([TwistedFiltrationProof](TwistedFiltrationProof.md)).

## Uniform coordinates

For a form $B$ and center $v$ use the neighborhood of zero cut out by
$\psi(B(-v,y))=1$ (the private set `W`). This is a neighborhood by
continuity of the functional and local constancy of the additive character
(lemma `neighborhood`). The inverse phase at scale $c$ is trivial on $c^2$
times that neighborhood because the inverse square in its center cancels
the square on the argument (lemma `conductor`). The phase is also trivial
at every $y$ with $B(v,y)=0$ (lemma `vanishing`), hence on the kernel of the
projection whenever $B(v,-)$ vanishes there.

The private lemma `coordinates` feeds these facts to
`exponentialCoordinates`. By `TwistedLattice.shrink`, the scaled compact
lattice eventually lies in the neighborhood where the direction and
character formulas hold, uniformly in the scale parameter of those
formulas. In `coordinates` the subgroups, the character and the conjugator
may all depend on this parameter.

## The ambient subgroup

Apply `exponentialBounds` to the given realization and `twistedDuality` to
the two skew forms. This gives the fixed lattice $Z$ with scaled duality
and the moving axes $A,B$. Put $L=(A\times B)\times Z$ and let $\Lambda$ be
its image under doubling the moving coordinates. Doubling is a continuous
linear equivalence, so $\Lambda$ is compact open (lemma `doubled`). The
projection $\pi((x,y),v)=((x,0),q(v))$ is idempotent. It preserves
$\Lambda$ by the first conclusion of `twistedDuality` at scale one (lemma
`at_one`), and it kills $\ker d\times\ker d'$ by the kernel assumptions.

Use `chartContraction` on $\Lambda$ with the projection $\pi$ to obtain
$s$, the sequence $t_n=s^n$ and a compact enlargement set $S$. The ambient
application of `coordinates` uses the bracket phase test from
`twistedDuality`, the conjugator $a(t_n)$ and this $S$. Choose open
subgroups $K_n$ on the resulting tail and repeat one choice on the finite
initial segment (lemma `chooseSeq`). The chart image description of $K_n$
then gives the growth and contraction conclusions of `chartContraction`.
In particular the coordinates of the next positive intersection belong to
$t_nS$ and hence to the enlarged subgroup in `WhittakerCoordinates` at
level $n$.

## Restriction to the fixed subgroup

Compose $i$ with $v\mapsto(0,v)$ and $\rho$ with $\iota$. Projection to
$T$ is a continuous left inverse to this inclusion, so the inclusion is an
embedding. The chart and bracket restrictions therefore give an
exponential realization for $f$. At scale $c$ pull $U,Q,\chi$ back along
$x_c=\operatorname{Ad}(a(c))\circ\iota$. Continuity preserves closedness of
the factors and local constancy of the character (lemma `pullback`). The
direction tests restrict because $p(0,v)=(0,qv)$, and the phase restricts
by $\beta_0((0,z),(0,v))=\beta(z,v)$ (lemma `restrict_phase`). The second
application of `coordinates` now has conjugator one, the empty enlargement
set and the fixed bracket phase test. Its open subgroup is exactly
$f(t_nZ)$, so the given Haar identity applies to it.

Finally, shrink the undoubled lattice $t_n L$ into the same neighborhood
of the direction tests. This gives both moving axis conditions and the
projection condition there. Combining the two coordinate systems on a
common tail supplies the hypotheses of `twistedFiltration`, which gives the
asserted family of compact types and the positive comparison factor.

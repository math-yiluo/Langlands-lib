# The dihedral calculation one constituent at a time

`DihedralComparisonStatement` applies the type (a) calculation of
`DihedralClassStatement` to the ordinary recursive diagram. The comparison
is between Arthur, *The Endoscopic Classification of Representations*,
§3.3, p. 143, (3.3.9)–(3.3.10) with the identity quotient, and Labesse and
Langlands, *L-indistinguishability for SL(2)*, §6, Proposition 6.7,
pp. 774–775. The two inverse characters, local signs, and the specialization
of the index to one for the split group follow the conventions on pp. 762,
766 and 773–774 of the latter paper, as in `DihedralClass`.

## The comparison at a radius

Take a quasisplit site in a Hecke diagram satisfying `Inputs` and any
$t\geq 0$. The statement obtains the class expansion of the invariant
distribution on the component, a stable expansion of the recursive
residual, and stable expansions on all proper targets. The difference of
the invariant and stable class expansions satisfies the class identity
with these target expansions. This part applies before fixing any
dihedral class. The transfer and stability hypotheses are those of
`HeckeProper`, including realization on finite sets of places and
stability of the quasisplit residual.

Now let `P` be a `Dihedral.Pair` at $c$. In particular the source is
split $SL_2$, the twist is ordinary, and the two distinct classes of
inverse characters on one norm-one torus transfer to $c$. At a level
containing the exceptional places, `SoleFibre` requires this datum to be
active. On the active data only those two classes can have nonzero stable
class forms above $c$. This is a hypothesis on the fibre, independent of
the chosen test. The torus coefficient in this diagram is $1/4$.

## The individual multiplicity

`PacketTest` gives a finite system of local characters and signs with
outside spherical factor one. Assume `Separates`, meaning that a test at
each indicated place can isolate any one local label with trace one and
all others zero. For each tuple $a$ of labels the conclusion `Pair.Check`
provides a product at the prescribed level with product trace
$\delta_{ab}$ on every tuple $b$, and a matching test at every datum.

Let $x$ and $y$ be the invariant and stable class values on this product,
$T$ the sum of the two torus class values on its match, and $s(a)$ the
product of the local signs. The type (a) multiplicity is
$m_{LL}(a)=(1+s(a))/2$. The comparison gives

$$
 x-y=\frac{T}{4},\qquad
 x-m_{LL}(a)=\left(y-\frac12\right)+\frac{T-2s(a)}4.
$$

Every multiplicity function $m$ presenting the invariant class on all
such products has $m(a)=x$. Hence if $T=2s(a)$, agreement with the
Labesse–Langlands discrete multiplicity at $a$ is equivalent to the
stable value $1/2$ on its isolating test. The error formula itself needs
neither a presentation by $m$ nor the character evaluation $T=2s(a)$.
The result does not construct an automorphic packet or establish the
support and interpolation hypotheses for a particular torus character.

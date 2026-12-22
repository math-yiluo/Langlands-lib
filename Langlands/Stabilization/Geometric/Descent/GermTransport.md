# Transport of unipotent distributions along regular orbital germs

Arthur, *A stable trace formula II. Global descent formulas*, §1,
pp. 11–14, constructs the bases using the semisimple and unipotent
coordinates. Here is a conditional construction of the associated
ambient linear forms using regular orbital germs as in §4, pp. 55–56.
The unipotent coordinates range over the full indicated families,
including the nonorbital distributions discussed on pp. 16–17.

Fix a `JordanSlice` and choose ordinary or stable orbital germs. Write
$L$ and $R$ for the linear germ maps on the ambient and descendant
test spaces. `Matches f t` requires $Lf=Rv$ for a component mean $v$
of $t$. On the ordinary side this uses lifts of rational components.
On the stable side it uses stable representatives and realizations of
rational points of the component scheme.

`GermTransport` specifies the following local inputs.

* The simultaneous regular locus is sampled near one and regular
  orbital integrals have compatible lift normalizations on each side.
* Every ambient test has a match, and every descendant test has a match.
* Every relevant unipotent form $E$ annihilates $\ker R$. In the ordinary
  case these are the unipotent labels on the chosen component. In the
  stable case they are the stable unipotent labels.

These analytic inputs are hypotheses. The construction does not assume
a correspondence of labels or a relation between coefficients.

Choose for each $f$ a test $v$ with $Lf=Rv$, obtained from a match.
`transport` sends $f$ to $E(v)$. Equal germs imply equal evaluations
by subtraction and the kernel condition. Applying this to sums and
scalar multiples proves linearity. It also proves independence of the
choice of transport data for the same slice, germs and bases. The
transported form annihilates $\ker L$, so in the stable case it
annihilates the ambient stably null tests.

On matched tests the evaluation is that of the corresponding orbit
average at $t$ by the calculation of `ComponentMeans`. Matching in both
directions therefore identifies equality of the transported forms with
equality of their orbit averages. Assuming compatibility of the component
actions, including surjectivity of the stable projection on the stable
side, these averages are nonzero and determine exactly one local orbit.
The same is true of the transported forms. Identifying them with a
specified ambient basis requires its Jordan normalization.

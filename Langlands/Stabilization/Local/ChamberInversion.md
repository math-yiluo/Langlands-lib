# Chamber sums of shifted affine coefficients

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VIII.1.3, printed pp. 938–940 (PDF pp. 378–380), defines a sum in (1)
and proves its finiteness in Proposition (i). The weights are those of
VIII.1.1, pp. 935–936, and the poles are as in VIII.1.2, pp. 936–938.
The source is `moeglin-waldspurger-2016-twisted-stabilization-2`,
SHA-256 `d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`.

## From chambers to shifts

Use the finite arrangement of `GMFamily.parabolics R a` with $R$ closed
under negation. The coroot ray of $r$ in $a$ is represented by its
orthogonal projection `restrictedRoot a r`. A `Direction` for a chamber
$P$ is a linear form $w$ positive on its positive coroot rays and
nonnegative on all height vectors in the open chamber. These two
conditions concern different cones. The second ensures a lower bound
for $w$ on any translate of the chamber.

`ChamberInversionStatement` asserts existence of these directions. If
the denominator has factors $z^d-c$ with nonzero lattice exponents $d$
on the specified rays, $t w$ satisfies the inequalities `DeepShift`
for all sufficiently large real $t$. Here the coroot representatives may
be scaled by any positive factor to obtain lattice exponents.

## The sum

Fix an origin of the affine height lattice, write $\Lambda$ for the
resulting lattice and let $\varphi$ be an affine function as in
`ClearsAt` with this denominator. With Haar probability measure and an
admissible shift $\nu_P$ for each chamber, `chamberSum` is
$$
 \sum_{x\in\Lambda}\sum_P \omega_P(x)
 \int_{a^*/\Lambda^\vee}
       \operatorname{coefficient}(\varphi,x)
       \bigl(\exp(\nu_P+i\mu)\bigr)\,d[\mu].
$$
`summand` includes the weight. The inverse affine exponential at $x$
has already been included in `coefficient`. The statement gives
finiteness of the set of $x$ contributing even one nonzero term, as well
as termwise and total independence of the shifts for the chosen directions.
In Lean the outer sum is a `finsum`, used here with this support assertion.

This is the chamber and Fourier calculation in (1). Specializing
$\varphi$ to the weighted character requires its rationality and pole
theorem. Dependence only on the induced representation and construction
of the map ${}^c\phi_{\widetilde M}$ require additional representation
theory.

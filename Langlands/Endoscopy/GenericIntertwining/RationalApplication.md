# Normalized Whittaker equations from rational chains

`RationalWeyl.Chamber` uses the field `E.field` of a `PairAssembly`, its
canonical nonarchimedean topology and its Borel space. Near a chamber
point $s$, excluding $s$ itself, it requires a chain of maximal steps
for the unnormalized operator and its two Whittaker functionals. The
coefficient attached to a move is the Shahidi expression at its own
slope. At the splits in the chain the scalar measure in the root entries
must be the self-dual measure of the assembly. The measure comparison
itself works for any common scalar Haar measure. For the initial order
one can instead supply `Lift.Segment.Carried`.

`Chamber.comparison` applies `Chain.whittaker` after matching the grades
near $s$. For the carried case the enumeration is empty and the coefficient
is one. The decomposition of the Arthur line and the assumed normalization
on a punctured neighborhood of zero give the required rescaling. The
line evaluations supply the continuation of the source functional,
meromorphic evaluations of the unnormalized operator and regularity of
the normalized evaluations. The subgroup used for these evaluations and
the level used in the chain need not coincide.

With transport of the scalar factors, the product limit is one. Thus
`Chamber.whittaker` gives $\Omega_w\circ R=\Omega$ at zero.
`Chamber.exceptional` uses the chamber argument on the residual lift.
It compares the original and residual normalizing scalars using the root
permutation and the specified equalities of the two $L$ values and the
epsilon value near zero. It translates the residual operator and pulls
back the final functional to obtain $\Omega_w\circ R=\Omega_\varepsilon
\circ L(\varepsilon)$ on the original model. The conjugator must belong
to the subgroup for the line evaluations.

These conditional implications implement the classical reduction in
AGIKMS, arXiv:2410.13504v3, Theorem 1.8.1(1) and §§2.1–2.3. They do not
establish existence of the chains, the maximal comparisons, the analytic
inputs or the identification of a given group and parameter with the
scalar data. The exceptional implication takes the conjugator as input.

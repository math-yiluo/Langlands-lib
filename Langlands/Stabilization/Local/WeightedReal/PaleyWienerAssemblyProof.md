# The Weyl-invariant lift from unitary twists

`paleyWienerAssembly` proves `PaleyWienerAssemblyStatement`. Given the
prescribed scalar values $v(f,y)$ on unitary twists, it constructs the
unique continuous complex linear map $T$ from compact smooth tests into
`PW.Levi.fixed P ρ` whose values there are $v$.

This is the analytic step in Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1 (2016), V.1.2, p. 472, just before
(3). The inputs are the entire extensions with the estimates (1) and
(2) on p. 470 and a coordinate form of Weyl symmetry. The proof applies
the compact-support gluing argument of p. 473 directly to the
Paley–Wiener families. The inverse Paley–Wiener transform and the
construction of the scalar values from weighted characters are outside
this result.

## Determination by unitary values

Write $A$ for `axisValues P`. A component of a family in `PW.Levi.Families P`
belongs to some stage of positive radius. By `Data.readStage_full` every
row of that component is entire. Thus `PW.entire_ext_imaginary` shows
that two rows agreeing on imaginary twists agree everywhere. Applying
this for every Levi and elliptic index proves `axisValues_injective`.

## Continuous lifts and their agreement

Fix a compact set $K$. For each Levi $a$, `lift_product` uses the given
linear extension on `testsOn V K`, with radius allowed to depend on both
$K$ and $a$. In the notation of IV.1.3, pp. 430–432,
`EllipticEstimates.lift_stage` with `PW.imaginaryAxisBound` bounds the
full weighted seminorms by continuous seminorms on the test space. This
gives a continuous linear map into the stage at the chosen radius. The
stage inclusion into the inductive limit is continuous. Taking the
product of these maps gives a continuous linear lift $S_K$ satisfying
$A(S_K f)=v(f,\cdot)$ for tests vanishing off $K$.

The lemma `glue_tests` first chooses a lift for each $f$ using its
compact topological support. Injectivity of $A$ identifies that choice
with $S_K f$ whenever $f$ vanishes off $K$. Thus no agreement of the
chosen radii or extensions has to be assumed. For addition, take $K$ to
be the union of the supports of the two tests and apply linearity of
$S_K$ there. For scalar multiplication the support of one test suffices.
The resulting map is continuous by `continuous_of_continuous_testsOn`,
since its restriction to every compact support space is $S_K$.

## Weyl invariance and uniqueness

For $A(g)=v(f,\cdot)$, a group element $\sigma$ and an axis point $y$,
`AxisSymmetry` supplies one finitely supported row $c$ giving
$$
 A(\rho(\sigma)g)(y)=\sum_z c_z A(g)(z)
   =\sum_z c_z v(f,z)=v(f,y)=A(g)(y).
$$
Injectivity gives $\rho(\sigma)g=g$ in `AxisSymmetry.fixed_of_values`.
This realizes the invariance condition of IV.1.4, p. 433, for the given
action on the product. Restricting the codomain to the fixed submodule
preserves continuity for its induced topology. Any two such maps agree
on each test by the same injectivity, which proves uniqueness.

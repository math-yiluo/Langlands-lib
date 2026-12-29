# The geometric formula and uniform spectral estimates

`Twisted.twistedRealization` proves `TwistedRealizationStatement` by
combining the regular and geometric calculations with a single linear
choice of representatives. This is the conditional construction on the
specified charts in Mœglin–Waldspurger, vol. 2, VIII.4.4, pp. 975–978.

## Constructing the class

For the hull hypothesis of `twistedBounds`, specialize `twistedArthur`
to label spaces in universe zero. Keep the equality of hull volumes,
integrability and linearity. From the simultaneous support bound keep
the vanishing of `D.integral` outside the compact set of labels.
Together with `twistedLift` and `twistedLinks` this gives `Epsilon.Away`
after pulling back the compact bound along the given label map $b$.

Write $I^E-I$ for the endoscopic integral minus the invariant integral.
In the difference of the two compact rows the bottom term evaluates
$\theta^E-\theta$. Moving it across the equality gives the comparison
class $\theta-\theta^E$ for $I^E-I$ outside the compact bound. This
order is opposite to the auxiliary definition printed after VIII.4.4(5),
p. 977. See the [exterior identity](TwistedBoundsProof.md#exterior-identity-and-sign).

For each Levi label $y$, take the ambient label $z$ in the paired germ
hypothesis. `twistedDimension` at $y$ and $z$ supplies the two finite
dimensionality proofs needed to obtain `GermRows`. Apply `twistedPatching`
to these expansions, the induction hypotheses and the exterior identity,
using the support, detection, equisingular, germ and evaluation theorems.
The domain is precisely the classes satisfying `Admissible`. The resulting
`Epsilon.Realizes` identifies the unique class $\epsilon(f)$ with the
prescribed regular values. For a distribution over the fibre of $y$,
its value on the component at the height of $y$ is the defect. For a
geometric distribution the component functionals have finite support in
height and their sum on $\epsilon(f)$ gives the defect.

## Evaluating a representative

Choose the linear representative $u$ in `Epsilon.Realizes` once. For
each input its value is bi-invariant under some compact open subgroup,
which may depend on that input. Separately, at each common regular point
$p$, `twistedLift` supplies a tuple $d$ transferring to the evaluation
$e_p$. Each component of $d$ has stable support over the singleton label
$\{P(p)\}$.

The lemma `on_orbits` works for **every** tuple transferring to $e_p$.
The source stability laws put $e_p$ in `sourceGeom`. By `C.descends`
and `endoscopicIntegral_transfer`, the endoscopic term on $e_p$ is the
weighted sum $W(d,[f])$ given by `C.E.weighted C.stable`. For a test $f$
with admissible class $[f]$, `localRowsLaws` expands the invariant term
as the uncorrected row minus the proper Levi rows. `RegularIntegral`
identifies that first row with the quotient integral $D(p,f)$ defined
by `D.integral`. Evaluating the class of $u([f])$ at $p$ thus gives

$$
  e_p\bigl(u([f])_{H_M(p)}\bigr)
    = W(d,[f]) - D(p,f) + \sum_l I_l(e_p,\phi_l(f)).
$$

Here the left side is the normalized Levi orbital integral of the
indicated height slice. The plus sign on the lower rows comes from
subtracting the invariant recursion (vol. 1, II.1.6 and II.1.15).

## Transporting the same lift

For each torus realization, `every_spectrum` applies `twistedLattice`
with `projectedLattice` and `reductiveRationalPointDensity`. This gives
a full projected lattice and an additive equivalence taking the source
height to the projected height pointwise. `Epsilon.heightChange` with
`orbitalQuotient` supplies a transport along this equivalence.

Take any such transport $T$. The compact correction $c$ in
`Epsilon.Realizes` is linear. Since transport on classes is linear and
commutes with compact inclusion $\iota$, it gives

$$
  T(\epsilon(f)) = T(\theta(f)) - T(\theta^E(f)) + \iota(c(f)).
$$

Fix a coroot map and a family $\pi$ for which both transported theta
classes satisfy `HasSpectrum` at $f$. `EpsilonSpectrum.epsilonSpectrum`,
using `EndoscopicSpectrum.linear` with `fourierSeries` and the coefficient
identities of `orbitalClassCoefficient`, gives `HasSpectrum` on the
complex span of $\pi$ for $T(\epsilon(f))$.

The transported test `T.test (u f)` represents this class. Its underlying
function is unchanged, so the same subgroup works, and compatibility of
evaluation gives the required regular values. The coefficient identities
transfer rapid decrease to the test and identify its spectral functions
with the imaginary restrictions of coroot-rational functions. Thus the
same $u$ works for every such choice of torus, transport and spectral
family under the two theta hypotheses.

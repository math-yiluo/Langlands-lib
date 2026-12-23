# Arthur's argument for unitary central character

`ArthurTrickStatement` states the deduction in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, X.4.5(ii),
pp. 1195–1196 and the remark on p. 1196. The point is to compare the two
weighted characters when geometric stabilization is available only in
proper ambient Levi spaces.

## The generators

`ArthurTerm` records the trace or descent inputs for a single evaluation
of a generator of the complexified Grothendieck space. The two functions
`ordinary` and `endoscopic` compute its values on the two sides.

* For $M=G$ the diagonal term uses the transferred trace and the unique
  translate over $M$. Its stable invariant character is the supplied trace
  on the stable quotient.
* For $M$ proper and a tempered generator, the ordinary input is the trace
  of the transferred representation on the ordinary Levi maps. The
  auxiliary input `trace` is its stable analogue before invariantization,
  and `recη` supplies the compact comparison recursion of X.4.2. The
  functional $\tau$ includes the chosen height coefficient. These trace
  formulas are single-group inputs at the parameters under consideration.
  The set `above` contains the top translates, excludes the inducing
  node and is closed under the proper endoscopic subtractions. Thus the
  ordinary vanishing away from the inducing node can be used at every
  stage of the stable recursion.
* For induction from a proper relevant $R'$, `ordinary` is the ordinary
  descent formula of X.4.2 with transferred inducing data. `endoscopic`
  is the original sum of X.4.4. Its inputs are those of `RelevantDescent`,
  including stable descent, compatibility of transfer with constant terms
  and the integrability needed for regrouping. `identify` realizes the
  inducing endoscopic values on the comparisons in `GeometricStabilization`.
  For each complementary $L$, `geometry` requires geometric stabilization
  on that family only if $\mathfrak a_L^G\ne0$. Indeed
  $\mathfrak a_M^G\oplus\mathfrak a_L^G=\mathfrak a_R^G$ and proper
  induction gives $\mathfrak a_M^G\ne\mathfrak a_R^G$. Hence every such
  $L$ is proper.
* For nonrelevant induction the ordinary transfer is zero. On the
  endoscopic side the inputs are the elliptic expansion and compatible
  auxiliary blocks of `NonrelevantDescent`.

The first assertion compares the two evaluations in all four cases.

## The neighborhood and the axis

`ArthurFamily` fixes the central character $\chi$, a class $\pi$ in the
complexified Grothendieck space for that character, a test and a height.
The spectral space has finite coordinates $z_j\in\mathbb C$ with imaginary
axis $\operatorname{Re}z_j=0$ for all $j$. The ordinary and endoscopic
values are linear in the class. At $\pi$ they are the invariant recursions
on the diagonal comparison test, as in X.4.5(i). `decompose` is the
representation-theoretic input from p. 1196 that a unitary central
character places $\pi$ in the span of the indicated generators. `term`
supplies their data on the common regular locus in a neighborhood of the
axis allowed to depend on the generator. `ordinaryValue` and
`endoscopicValue` give the two individual evaluation formulas there.

Under $|\chi(t)|=1$ for every central element, the conclusion gives one
open neighborhood of the entire imaginary axis on which the invariant
characters agree wherever the common regularity condition holds. This
locus is an input, since the individual inducing terms can have singular
parameters. For the unitary representation remark, the analytic inputs
are local constancy at each axis point for both evaluations at $\pi$ and
accumulation of the common regular locus at every such point. They yield
equality everywhere on the imaginary axis, including points omitted by
that locus. The statement does not derive the representation-theoretic
decomposition, trace formulas, or regularity from an abstract group.

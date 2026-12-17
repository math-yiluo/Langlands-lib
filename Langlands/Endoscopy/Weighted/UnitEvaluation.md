# The regular weighted integral in two Haar frames

`Unramified.UnitEvaluationStatement` compares the regular formula for
`Ordinary.J` with `twistedUnitIntegral`. It has three parts.

1. `UnitTestStatement` starts with a topological twisted space and a
   Hausdorff group. The normalizing point of `Ordinary` gives an origin
   for `TwistedUnit` because $\delta k=\operatorname{ad}(\delta)(k)\delta$.
   For any such unit with the same subgroup $K$ and origin in the chosen
   coset, the unit test is the very same indicator. The assertion includes
   local constancy and compact support. The orbit chart is a homeomorphism
   and $K$ is compact open.
2. `UnitMeasuresStatement` uses a locally compact, second countable
   Hausdorff group $G$, a twisted unit and a subgroup $H$. Each of two
   `UnitQuotientMeasures` gives Haar measures $dg,dh$ and a compatible
   quotient measure $d\nu$ on $H\backslash G$. Both ambient measures give
   mass one to $K$. Equality of the two subgroup volumes on one compact
   open subgroup of $H$ is enough for equality of all three measures.
   This follows from Haar uniqueness and the description of a compatible
   quotient measure by a normalizing function in
   `Langlands.Analysis.Local.QuotientNormalizingFunction`.
3. `UnitSpanStatement` uses both sets of topological hypotheses. It
   asserts $R.r(\gamma)=z$ for every pair $(\gamma,z)$ in the complex
   span of the pairs presented by `IsUnitEvaluation` over the given
   nonarchimedean local field. This formulation accommodates translated
   auxiliary distributions expressed as finite sums of orbital evaluations.

## Regular presentations

Use $\delta$ for the element in the twisted space and $H$ for the subgroup
of its centralizer used for integration. In the regular application $H$
is the group of rational points of the connected centralizer. The two
measure systems satisfy the hypotheses above. Use the first one for
$R.J$ and the second one for the scalar. `IsUnitEvaluation` asks that for
every locally constant compactly supported test $f$ the descended integrand
be integrable for the first quotient measure and
$$
 R.J(dg,f)(\gamma) = |D(\sigma)|_F^{1/2}
 \int_{H\backslash G} f(x^{-1}\delta x)\,\omega(x)\,v(x)\,d\nu(x).
$$
Here $\sigma$ is the given linear automorphism for the discriminant,
$\omega$ is trivial on $H$ and $v$ is `twistedWeight` for the given
height family, left invariant by $H$. The scalar $z$ is the value of
`twistedUnitIntegral` for these same data in the second frame. In
particular $z$ has no component divisor. That divisor enters in
`transferredRegularSum`. The equality of the two unit evaluations then
extends by linearity to the stated span.

These assertions compare the formulas given the regular presentation.
The identification of the actual Lie action, heights and regular
orbital distributions with those data, and the agreement of the torus
volumes on a compact open subgroup, are separate geometric inputs.

The comparison is derived from C. Mœglin and J.-L. Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1 (2016),
II.1.2 pp. 185–186, II.1.5 p. 196 and II.4.1 p. 300
(`moeglin-waldspurger-2016-twisted-stabilization-1`, SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`),
and J.-L. Waldspurger, *À propos du lemme fondamental pondéré tordu*
(2009), §§2.2–4 pp. 122–124
(`waldspurger-2009-twisted-weighted-fl`, SHA-256
`dd496bd6ad951eae5585496abe3d46ecff353f4ba1888c4400ac5ad39cc9a647`).

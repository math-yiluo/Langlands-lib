# Rational Lie classes in cocharacter coinvariants

`Langlands.Endoscopy.Weighted.GeometricLie.ordinaryKernel` proves
`OrdinaryKernelStatement` from [OrdinaryKernel](OrdinaryKernel.md), with
all of its binders and in the universe `u` of the statement.

## Setting and notation

Let \(F\) be a nonarchimedean local field with separable closure \(K\) and
\(\Gamma=\operatorname{Aut}_F(K)\). Let \(M\) be a quasi-split group, \(x\) a
rational Lie vector of \(M\), and \(j:T\to M\) a maximal torus representing the
full Lie centralizer of \(x\). Write \(Y\) for the geometric cocharacters of
\(T\) with the Galois action `torusAction F K T`, \(\pi_1(M)\) for the algebraic
fundamental group with its Galois action (`fundamentalGroupGalois`), and
\(\varphi:Y\to\pi_1(M)\) for `torusFundamentalMap F K T hT M _ j`. Let \(P\) be a
geometric root datum of \((M,T)\) (`IsGeometricDatum`) with integral coroot
span \(Q^\vee\subseteq Y\), and \(d:H^1(F,T)\to (Y_\Gamma)_{\rm tors}\) an
isomorphism satisfying `IsTorusClassMap`. For a choice \(A\) of transporters
(`LieClassPoints`) the ordinary class of a rational class \(c\) is the element
\(d(\operatorname{classInvariant}(A,c))\) of \(Y_\Gamma\).

The statement says that \(\delta\in Y_\Gamma\) is an ordinary class if and only
if \(\delta\) is torsion and is the image of an element of \(Q^\vee\). The proof
combines three facts:

1. the torus classes of the rational classes are exactly the classes of
   \(H^1(F,T)\) that become neutral in \(H^1(F,M)\);
2. a class \(y\in H^1(F,T)\) becomes neutral in \(H^1(F,M)\) exactly when
   \(\varphi_\Gamma(d(y))=0\);
3. the kernel of \(\varphi_\Gamma:Y_\Gamma\to\pi_1(M)_\Gamma\) is the image of
   \(Q^\vee\).

## Right exactness of coinvariants

`coinvariants_map_eq_zero_iff` holds for any surjective intertwiner
\(\varphi:V\to W\) of integral representations: an element \(\delta\) of the
coinvariants of \(V\) is killed by the induced map exactly when it is the image
of an element of \(\ker\varphi\). Write \(\delta=[y]\). If \([\varphi(y)]=0\),
then \(\varphi(y)\) lies in the span of the elements \(\tau_g n-n\). Each of
these is \(\varphi(\rho_g m-m)\) for a preimage \(m\) of \(n\), so the span is
contained in the image under \(\varphi\) of the span of the elements
\(\rho_g m-m\). Hence \(\varphi(y)=\varphi(k)\) with \(k\) in the latter span,
\(y-k\in\ker\varphi\), and \([y-k]=[y]\). Conversely
\([\varphi(y)]=[0]=0\) for \(y\in\ker\varphi\).

`torsionMap_eq_one_iff` records that `torsionMap` kills a torsion class
exactly when the map on the full coinvariants kills its underlying element.

## Neutral classes and the fundamental group

`reductiveClassesMap_torusToReductive` identifies the composite of
`torusToReductive` with `reductiveClassesMap` along \(j\) with the torsion map
induced by \(\varphi\). Both are induced on coinvariants by the same composite
of intertwiners, by `Coinvariants.map_comp`.

`schemeH1Map_neutral_iff` proves fact 2. It uses `reductiveInvariant_holds`
(the statement `ReductiveInvariant`) and `reductiveDuality` (the statement
`ReductiveDualityStatement`) for the quasi-split group \(M\). Let \(d_M\) be the
class map of \(M\) given by `reductiveDuality`. The torus clause of
`ReductiveInvariant` shows that \(y\) has reductive invariant
`torusToReductive (d y)`. Naturality along \(j\) then shows that \(j_*y\) has
invariant `reductiveClassesMap j (torusToReductive (d y))`. Uniqueness of the
invariant gives that this element equals \(d_M(j_*y)\). The normalization in
`ReductiveDualityAt` says that \(j_*y\) is neutral if and only if
\(d_M(j_*y)=1\). By the previous lemma this element is the torsion map of
\(\varphi\) applied to \(d(y)\).

## Rational classes and the neutral fibre

`affinePointsTarget_centralizerEquiv` shows that `centralizerEquiv` followed by
\(j\) on geometric points is the inclusion of the stabilizer of \(\bar x\) in
\(M(K)\). This holds because the inverse of `centralizerEquiv` is given by
\(j\) on points. Consequently `schemeH1Map_mapContinuousH1` states that changing
coefficients along `centralizerEquiv` and then applying `schemeH1Map` along
\(j\) equals `StableOrbit.includeH1`. It is checked on a cocycle representative.

`exists_classInvariant_iff` proves fact 1 for any choice \(A\) of transporters.
It uses `StableOrbit.parametrization`, which gives a bijection \(p\) from the
rational classes to the classes in the stabilizer that are neutral in the
cohomology of \(M(K)\) (`StableOrbit.Kernel`). The underlying class of
\(p(\operatorname{rationalClass}(g))\) is the transporter class of \(g\). By the
field `class_repr` of \(A\), the invariant of the transporter \(A(c)\) is
therefore \(p(c)\).

- If \(y=\operatorname{classInvariant}(A,c)\), the previous lemma identifies
  \(j_*y\) with the inclusion of \(p(c)\), which is neutral.
- If \(j_*y\) is neutral, let \(k\) be the class obtained from \(y\) by changing
  coefficients along the inverse of `centralizerEquiv`. Changing back recovers
  \(y\) (the private lemma `mapContinuousH1_leftInverse`, checked on cocycle
  representatives). So the inclusion of \(k\) is neutral and \(k\) defines a
  point of `StableOrbit.Kernel`. For \(c=p^{-1}(k)\) the invariant of \(A(c)\)
  is \(k\), hence \(\operatorname{classInvariant}(A,c)=y\).

## Assembly

`maximalTorusQuotient`, applied to `torusFundamental`, shows that \(\varphi\) is
surjective with kernel \(P\)`.corootSpan ℤ` \(=Q^\vee\). By right exactness, an
element of \(Y_\Gamma\) is killed by \(\varphi_\Gamma\) exactly when it is the
image of an element of \(Q^\vee\) (fact 3).

- If \(\delta\) is the ordinary class of \(c\), let
  \(y=\operatorname{classInvariant}(A,c)\). Then \(\delta\) is torsion because
  \(d(y)\) is a torsion class. By facts 1 and 2 the torsion map of \(\varphi\)
  kills \(d(y)\), so \(\varphi_\Gamma(\delta)=0\) and \(\delta\) is the image of
  a coroot sum.
- Conversely, suppose that \(\delta\) is torsion and the image of an element of
  \(Q^\vee\). Let \(t\) be \(\delta\) as a torsion class and \(y=d^{-1}(t)\).
  Then \(\varphi_\Gamma(\delta)=0\), so \(j_*y\) is neutral by fact 2. Fact 1
  gives a rational class \(c\) with \(\operatorname{classInvariant}(A,c)=y\),
  and its ordinary class is the underlying element of \(d(y)=t\), that is
  \(\delta\).

## Sources

The lattice description is the one in [OrdinaryKernel](OrdinaryKernel.md):
Waldspurger, *Endoscopie et changement de caractéristique. Intégrales orbitales
pondérées*, §7.1, p. 1811, for the ordinary labels, and Halleck-Dubé, §16.1,
p. 150, for the decomposition of rational classes by the kernel of
\(H^1(F,T)\to H^1(F,M)\). The identification of \(H^1(F,M)\) with the torsion
coinvariants of the algebraic fundamental group is local duality for
quasi-split groups, in the z-extension normalization of Kottwitz, *Stable
trace formula. Elliptic singular terms* (1986), Theorem 1.2. In the Library it
is the statement `ReductiveDualityStatement`, proved as `reductiveDuality`;
see [ReductiveDuality](../LocalDuality/ReductiveDuality.md).

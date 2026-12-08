# Stable base change at regular semisimple elements of a unitary group

Let \(D\) be a central simple CM datum over \(K/E\), with matrix degree \(n\), and let \(c\)
be a standard unramified chart at a rational prime \(p\). The module uses the universe-zero
parameters of [UnitarySphericalFundamentalLemma](UnitarySphericalFundamentalLemma.md).
The chart identifies the linear group with \(H=\prod_{w\mid p}\mathrm{GL}_n(K_w)\) and embeds
the unitary points \(G_0(\mathbf Q_p)\) into \(H\) by `chartUnit c`. If \(\theta\) is the
algebra involution in these coordinates, `chartTwist c` is the group automorphism
\(\alpha(x)=\theta(x)^{-1}\). The twisted norm is \(N(\delta)=\delta\alpha(\delta)\).

## The four propositions

- `IsUnitaryRegularSemisimple c gamma` requires the characteristic polynomial of the matrix
  \((\operatorname{chartUnit}(c,\gamma))_w\) to be separable for every \(w\mid p\). Over the
  algebraic closure this says that each matrix factor has distinct eigenvalues.
- `UnitaryRegularStableMatching c f φ` concerns each such \(\gamma\). The ordinary stable
  class \(X_s\) consists of the unitary points stably conjugate to \(\gamma\). The twisted
  norm fibre \(Y_s\) consists of the \(\delta\) in \(H\) for which \(N(\delta)\) is
  geometrically conjugate to the image of \(\gamma\). The proposition asks for systems of
  representatives of ordinary conjugacy in \(X_s\) and of \(\alpha\)-twisted conjugacy in
  \(Y_s\). For any such systems, bi-invariant Haar measures giving the two levels volume one,
  and `RegularOrbitalMeasures` with compatible centralizer measures, it requires
  integrability on every quotient. The ordinary and twisted stable sums are equal, and the
  ordinary sum is zero when \(Y_s\) is empty. The sums use the complex-valued functions
  attached to the rational Hecke functions.
- `UnitaryRegularSphericalFundamentalLemma` assumes that \(p\) is unramified in \(K\). For
  every `UnitarySphericalBaseChange c` and every spherical Hecke function \(\varphi\) on
  \(H\), the image \(B.\mathrm{hom}(\varphi)\) and \(\varphi\) satisfy regular stable
  matching. The structure of \(B\) specifies base change by norm pushforward of the
  normalized Satake transforms.
- `UnitaryRegularUnitFundamentalLemma` makes the same unramified assumption and requires
  regular stable matching for the two Hecke units, the characteristic functions of
  `unitaryLevel c` and `linearLevel K n p`.

The module states these propositions. Its matching relation uses the two associations
`V.AssociatedUnitaryHaar` and `V.AssociatedLinearHaar c` with a common
`V : UnitaryTangentVolume gamma`. They normalize Haar measures using tangent bases
transported to the reference centralizer, with a determinant-one change of basis after
projection to the CM type. Small Cayley boxes in those bases have the masses prescribed
by the common scale. This is the chart's expression of compatible Haar measures.

## The regular locus

Over an algebraic closure, the ordinary centralizer is a product of diagonal tori,
one for each unitary factor. A twisted centralizer lies in the centralizer of the twisted
norm. On the regular norm centralizer, \(\operatorname{Int}(\delta)\circ\alpha\) exchanges
the two geometric factors above each embedding of \(E\) and squares to the identity.
Its fixed group is isomorphic to one diagonal torus per pair. Thus both centralizers
are tori, and their Kottwitz signs are \(1\). The matching predicate uses that constant
sign directly, so it needs only the quotient measures and their association to \(V\).
See [Kottwitz 1986, pp. 238–239 and 243–244](https://www.numdam.org/item/CM_1986__60_2_237_0/)
and Clozel 1990, p. 255.

Regularity implies semisimplicity, and the regular centralizers are isomorphic tori
under the stable-conjugacy and norm identifications. Taking a reference torus and its
transported centralizer models therefore gives the regular statements from the
all-semisimple statements of
[UnitarySphericalFundamentalLemma](UnitarySphericalFundamentalLemma.md). The regular
statements can be proved directly. Clozel proves matching on the regular locus in
Theorem 1.1 and extends it to semisimple elements in §7, pp. 297–301.

In the chart, every regular semisimple \(\gamma\) is a norm. Its image has commutant
\(\prod_{w\mid p}K_w[\gamma_w]\), a product of finite étale algebras. This commutant is
preserved by \(\theta\) since \(\theta(\gamma)=\gamma^{-1}\). On the commutative
commutant, \(\theta\) is the order-two action from quadratic étale descent over its
fixed algebra. Hilbert's Theorem 90 applied to \(\gamma\theta(\gamma)=1\) gives a unit
\(\delta\) of the commutant with \(\gamma=\delta\theta(\delta)^{-1}\) in chart
coordinates. The vanishing implication has an impossible antecedent here and is
explicit in the local association condition used in descent.

## Use in unitary descent

Clozel's trace comparison uses local association on regular elements at every place.
At the good places of \(E\) nonsplit in \(K\), the chart has the unramified unitary
group, the quadratic twist on the linear group, and hyperspecial levels. When the
local factors are Hecke units, `UnitaryRegularUnitFundamentalLemma` supplies both
conditions of (4.15)(i) there. It identifies the ordinary stable orbital integral with
the twisted stable orbital integral at regular norms and gives zero for the ordinary
stable orbital integral away from norms. These local identities enter the global
geometric weight comparison. Lemma 4.6 also requires the twisted Euler–Poincaré
functions at infinity and a place with orbital integrals supported on the regular
elliptic set. [Clozel 1991, pp. 125–126](https://www.numdam.org/articles/10.1007/BF02699257/)

To vary the unramified factors, `UnitaryRegularSphericalFundamentalLemma` supplies
local association for the pairs \(b\varphi_v,\varphi_v\), using
`UnitarySphericalBaseChangeExistence` to provide the maps \(b\). This is the spherical
input to the comparison of Hecke characters in (4.17)–(4.21) and to the unramified
base change clause of
[ClozelUnitaryDescentStatement](../PEL/RightFrame/HarrisClozelUnitaryDescentStatement.md),
expressed there through `IsUnramifiedBaseChange`.
[Clozel 1991, Proposition 4.11, pp. 129–130](https://www.numdam.org/articles/10.1007/BF02699257/)

## Place in the proof programme

These are the propositions of item U1 of
`notes/harmonic-analysis/unitary-stable-base-change-fundamental-lemma.md`. The route to the
unit proposition starts with U2, the local unramified unitary product datum and
`Langlands.BaseChange.Unitary.UnramifiedUnitaryRegularUnitFundamentalLemma`. Its regular
stable conjugacy condition is expressed by conjugacy in the linear product.
U3 gives the fixed-point correspondence for the ordinary and twisted orbital integrals,
and U4 gives integral Lang surjectivity. U5 combines these to prove the local unit
statement. U6 identifies conjugation transport of the measures with
`UnitaryTangentVolume.IsAssociatedHaar`. U7 transports the local unit result to the charts.

## Sources

- Robert E. Kottwitz, *Base change for unit elements of Hecke algebras*, Compositio
  Mathematica 60 (1986), pp. 237–250. Printed pp. 238–239 give the normalized stable
  orbital integrals, compatible measures, equality at norms, off-norm vanishing, and the
  unit functions. The theorem and corollary in §1 give the fixed-point correspondence and
  matching on printed pp. 243–244. [NUMDAM](https://www.numdam.org/item/CM_1986__60_2_237_0/)
- Laurent Clozel, *The fundamental lemma for stable base change*, Duke Mathematical
  Journal 61 (1990), pp. 255–302. Printed p. 255 gives the stable sums in (1.1)–(1.2)
  and the compatible measures. Theorem 1.1(i)–(ii) on printed p. 256 gives the equality
  and vanishing for the spherical algebra. The extension to semisimple elements is in
  §7, printed pp. 297–301.
- Laurent Clozel, *Représentations galoisiennes associées aux représentations automorphes
  autoduales de \(\mathrm{GL}(n)\)*, Publications Mathématiques de l'IHÉS 73 (1991),
  pp. 97–145. Section 4.4, (4.15) and Lemma 4.6, printed pp. 125–126, give the local
  association condition and the trace comparison. Proposition 4.11, printed pp. 129–130,
  uses the comparison with varying spherical factors.
  [NUMDAM](https://www.numdam.org/articles/10.1007/BF02699257/)

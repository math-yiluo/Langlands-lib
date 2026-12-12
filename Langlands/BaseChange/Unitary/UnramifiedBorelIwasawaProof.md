# Iwasawa decomposition by extending and lifting a flag

For every `M : RationalBorelModel k B`, the theorem
`Langlands.BaseChange.Unitary.PrincipalSeries.unramifiedBorelIwasawaDecomposition`
proves [the decomposition](UnramifiedBorelIwasawa.md) for the given level.
Every \(g\in G\) has the form \(p\kappa\) with \(p\in\) `B.borel.P` and
\(\kappa\in\) `B.level.subgroup`. The proof works over any nonarchimedean
local field in the statement, in arbitrary universe `u`.

## The integral Borel

Write \(R=\mathcal O_k\) and let \(i:\mathcal B\to\mathcal G\) denote
`M.integralBorelMap.hom`. To apply `relativeParabolicQuotient` from
`Langlands.Global.IntegralIwasawaFamily`, we need parabolicity over every
field receiving a ring map from \(R\).

The lemma `integralBorel_fieldParabolic` splits according to the kernel of
such a map. An injection extends over the fraction field \(k\). On this
fibre `generic_comm` identifies the inclusion, via the two supplied generic
isomorphisms, with the geometric Borel `M.borelMap`. A nonzero kernel is a
nonzero prime of a discrete valuation ring, hence its maximal ideal. The map
then factors through the residue field, where `specialFibre_borelPair`
gives a geometric Borel. Each geometric Borel is parabolic. In both cases
`parabolic_of_field_factor` applies `parabolicFieldExtensionStatement` to
the connected reductive fibre and uses naturality of `Descent.pullbackComparison`
to identify the iterated pullback with the original field pullback of \(i\).

The generic parabolic and the special Borel are smooth. Flatness and local
finite type come from `IntegralModel`, so `smooth_of_generic_special_fibers`
gives smoothness of \(\mathcal B\) over \(R\). The ambient model is reductive
and \(i\) is a closed immersion by hypothesis. This supplies the remaining
data for the proper quotient \(q:\mathcal G\to\mathcal G/\mathcal B\).

## The factorization

Apply `IntegralParabolicCovering.exists_parabolic_integral_factor` to
\(y=\) `M.points.symm g`. The [integral covering proof](../../GroupScheme/IntegralParabolicCovering.md)
extends the flag \(q(y^{-1})\) by properness and lifts the resulting integral
flag to \(z\in\mathcal G(R)\). The lifting uses completeness of \(R\), its
finite residue field and connectedness of the special Borel. The quotient's
coset criterion gives \(yz\in\mathcal B(k)\) under the generic identifications,
so \(y=(yz)z^{-1}\) has the Borel factor on the left. Finally `M.points`
preserves multiplication, and `M.borel_eq` and `M.level_eq` identify the two
images with the required subgroups.

## Sources and scope

Casselman, *The unramified principal series of p-adic groups I. The spherical
function*, §1, printed pp. 391–392, equation (18), gives the order \(G=PK\)
for his special good maximal compact subgroup. Here the integral model
specifies the level directly. The proof uses the local argument in Getz–Hahn,
*An Introduction to Automorphic Representations*, Lemma B.2.4 and Theorem B.2.5,
printed pp. 543–544. Their theorem assembles local decompositions over a
global field. Here the two models are supplied locally, and beginning with
\(y^{-1}\) already gives a rational representative of the flag.

- `casselman-1980-unramified-principal-series-spherical-function`, SHA-256
  `60da50f9b423c9dec869196e01eefaf3c1745522795bdb0f0e3042db48c21cc1`.
- `getz-hahn-2024-automorphic-representations`, SHA-256
  `a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`.

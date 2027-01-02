# Basis coordinates for one twisted diagonal coefficient

`OrbitMatrixRealization` states the first two conclusions of
`OrbitMatrixAsymptotics` with a prescribed construction of the matrix.
For every characteristic-zero nonarchimedean local field, source space $X$
with admissible character $\omega$, ordinary Fourier datum $s$ and component
$t$, it asks for a single `OrbitMatrixData X s t` working for all compact
tests $h,f$. Write $G$ for the rational points and $Z$ for `fixedCenter X`.

## The two slots

Use the inducing representative of $t$, its parabolic, and the compact in
`s.compactData t.1`. `OrbitBasis.Bases` consists of two algebraic bases,
one of the compact induction picture for the inducing representation and
one of the compact induction picture for its smooth contragredient.
`OrbitBasis.basis` maps their tensor basis to the product compact picture
by `normalizedCompactProductChart` at the trivial character. This chart is
independent of the character by `normalizedCompactProductChart_eq`. Each
matrix index is thus a pair, and the two tests together use four basis
indices. No orthogonality or compatibility of the bases with compact types
is assumed.

`OrbitBasis.Parameter` is the finite torus of unitary unramified characters
in the chosen coordinates. `OrbitBasis.restriction` takes `OrbitSection.transform`
of a test, pulls it back to this cover and restricts to the compact picture.
The finite smooth family condition is part of `OrbitSection.Space`.
`OrbitBasis.coordinates` applies the inverse of `smoothTensorFamilyEquiv`
and `TensorProduct.equivFinsuppOfBasisRight`, then forgets the smoothness
proof on each scalar function. Thus `OrbitBasis.slot` gives one finite
support of functions for each test, valid on the entire torus. Its value
at $i,z$ is the $i$-coordinate of the restricted transform at $z$, by
`smoothTensorEvaluation_basisCoord`. Both $A$ and $B$ of `D.matrix` are
this same linear map.

## The kernel and the assertion

`OrbitBasis.measure` is `unitaryOrbitParameterMeasure` for the source
character Haar measure, including division by the order of the self-twist
group. `OrbitBasis.density` pulls back `GlobalForm.componentDensity` by the
orbit map. Write $m(z)$ for this density, $E_z$ for the compact restriction
equivalence `WeylSections.parameterFiberCompactEquiv` and $e_i$ for the
product basis. Write $R_z$ for the normalized product induction on the
actual twisted representative and $B_z$ for `SourceForm.representativeForm`,
which includes the inverse formal degree and is conjugate linear in its
first argument. For $g=\mathtt{q.out}$, `OrbitBasis.kernel` is

$$
 K_{ij}(q,z)=c\,\omega(g)\,
 \overline{m(z) B_z\big(R_z(\alpha(g),g) E_z^{-1}e_i,E_z^{-1}e_j\big)}.
$$

Here $c$ converts the ambient Haar measure of mass one on the source compact
to `X.D.dg`. The conjugation covers the density as in `OrbitSection.coefficient`.
There is no `sourceWeight` for the sum over ordinary indices.
`OrbitMatrixData` requires integrability of each
$A_i(h,z)\overline{B_j(f,z)}K_{ij}(q,z)$ for every $q$ and continuity of
its integral on $G/Z$. It permits no free choice of the kernel or slot maps.

The proposition requires $A(h)=0$ when the $t$-component of the given
Fourier transform vanishes. It also requires, for every $q$,

$$
 \int_G \overline{f(y)}\,\omega(g)\,
 \operatorname{orbitCharacter}(h)(g^{-1}y\alpha(g))\,dy
 = \sum_{i\in\operatorname{supp} A(h)}\sum_{j\in\operatorname{supp} B(f)}
   \int A_i(h,z)\overline{B_j(f,z)}K_{ij}(q,z)\,d\mu(z).
$$

These analytic properties and the identity are obligations of the
existence statement. This module gives the constructions and states the
result. It does not prove existence, select a truncation or calculate a
constant term.

## Source and adaptation

J.-L. Waldspurger, *La formule des traces locale tordue*, arXiv:1205.1100v2
(`waldspurger-2012-formule-traces-locale-tordue`, SHA-256
`1b9968515769449494c58d418cd3ddf79bbeed48f2b8b4ff02d2de8d81abc89d`),
§3.1 p. 48, §3.2 p. 49 and §3.3 through (1) p. 50. The first test there
is $f$ and the second is $h$. The formula here is internal to the ordinary
component and precedes outer integration. In the source the twist is
transported by a possibly parameter-dependent operator between two
induced spaces and the expansion uses orthonormal bases. Here it stays
in the first factor of the product action at $\alpha(g)$. Expanding the
sections in a fixed tensor basis keeps the entire pairing in the kernel,
so no identification of basis coordinates with inner products is needed.
The integration on the full fixed-centre quotient and the continuity of
individual entries are requirements of the Library formulation.

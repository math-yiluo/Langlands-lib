# Picard mass of an adjoint orbit

The local formula of Ngô, *Le lemme fondamental pour les algèbres de
Lie*, §§8.2.3–5, relates a groupoid cardinality to an orbital integral.
Here both counting characters are trivial. The integral uses the adjoint
action and the integral Lie test of §§1.7 and 1.12.

## Lie data

`ReductiveLieOrbit J` fixes a connected reductive group \(G\) over a
nonarchimedean local field \(k\), an integral model, relative Lie schemes
for both groups, and a rational Lie section \(x\). It includes an
isomorphism from the commutative group \(J\) to the scheme stabilizer
of \(x\). The Galois extension \(L/k\) is separably closed, with a
Hausdorff ring topology inducing that of \(k\). Finiteness of the
rational classes in the orbit over \(L\) is a hypothesis.

For \(J\) affine of finite type and a Haar measure \(dt\) on \(J(k)\),
`orbital` is the [stable Lie integral](../LieOrbital.md). The measure
on the acting group gives integral points volume one. `lieGroupHaar_right`
supplies right invariance. `coords` identifies the rational stabilizer
with \(J(k)\) as a topological group. By `coefficientStabilizerEquiv_extend`,
its inclusion into geometric isotropy agrees with extension of points
followed by the stabilizer isomorphism. Thus `normalized` follows from
`sectionFamily_isNormalized`.

## Comparison with a twisted quotient

Fix a model \(\mathcal J\) of \(J\) over \(\mathcal O_k\).
`PicardData` gives the geometric comparisons for
[`PicardPresentation`](PicardPresentation.md) independently of the
choice of \(dt\). In particular it requires the following data.

* An automorphism \(\rho\) of a valued extension \(\Omega/k\) preserves
  and reflects integrality. An action of \(H\) on \(Y\) has compatible
  automorphisms \(\sigma,\theta\). Their fixed points correspond
  equivariantly to the Galois-fixed points of the adjoint action,
  preserving the orbit condition, integral subgroup and Lie test.
* The stabilizer in \(H\) identifies with \(J(\Omega)\), respecting
  automorphisms and the rational stabilizer coordinates. The transporter
  conjugation formula holds. There are Lang equations for the chosen
  integral subgroup of \(H\) and for \(\mathcal J(\mathcal O_\Omega)\).
* The action of \(J(\Omega)/\mathcal J(\mathcal O_\Omega)\) on \(M\)
  agrees with the stabilizer action on the integral coset locus through
  the specified bijection. This bijection respects the twists. The
  twisted groupoid has finite skeleton.

`inclusion` maps the stabilizer on fixed points to geometric isotropy
by the inverse fixed group comparison. Equivariance at the base point
proves the stabilizer condition. `presentation` uses this map, `coords`
and the normalized family. The orbit maps are locally constant by
`conjugate_isLocallyConstant`. Compactness, openness and the volume of
the integral subgroup come from the group model.

The mass theorem applied with a Haar measure gives `finite` for this
twisted groupoid. `count` takes its cardinality with weight one.
The groupoid itself is independent of the chosen measure. Proof
irrelevance therefore lets `count_eq` use the mass computation for any
\(dt\), giving

\[
 m_{\mathcal J}=\operatorname{vol}_{dt}(\mathcal J(\mathcal O_k))
                    \operatorname{SO}_x(\mathbf 1,dt).
\]

For volume one this gives the integral directly. In general the
integral subgroup is nonempty open and compact, so its volume is positive
and finite. `orbital_eq_div` divides by this volume. For two presentations
of the same Lie data, `change_model` cross-multiplies the two formulas.

For two possibly different orbits and a morphism of their stabilizer
groups matching the measures, `balanced_iff` applies `haarCount` to the
two mass formulas. Write \(U,V\) for the integral subgroups, \(I\) for
the image of \(U\) under the induced map \(f\), and \(C=I\cap V\).
Equality of the stable integrals is equivalent to
\([V:C]m_{\mathcal J}=|U\cap\ker f|\,[I:C]m_{\mathcal J'}\).
This reduction leaves the geometric comparisons and the equality of
the weighted counts to be established in each application.

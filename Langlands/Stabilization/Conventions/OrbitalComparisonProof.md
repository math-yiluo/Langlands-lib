# Removing the full-Levi weight and comparing the quotients

`orbitalComparison` proves `OrbitalComparisonStatement` (module
`Langlands.Stabilization.Conventions.OrbitalComparison`), the comparison for
the connected-centralizer convention of Arthur, *A stable trace formula I*,
pp. 3, 15, 17 (`arthur-stable-trace-formula-I`, SHA-256
`16d531cfb5fec53364b51b35fa2fa63b333d768f393af9b486393261179b17cb`),
and Mœglin–Waldspurger, vol. I, I.2.4, pp. 34–35
(`moeglin-waldspurger-2016-twisted-stabilization-1`, SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).
The statement's Markdown page describes the conventions; this page describes
the Lean proof.

## The full-Levi weight and the discriminant

The height space of the full Levi has zero coordinates. The range of its
single vertex fills that space, hence so does its convex hull, and the empty
product measure is a Dirac measure of mass one, so the weight is one
(`weight_zero`). This reduces `fullSemisimpleJ` to
\[
 J=\operatorname{sqrtDiscriminant}(\theta,p)\int_{H\backslash G(F)}
 \omega(x)f(x^{-1}p\theta(x))\,d\nu_H
\]
when $\omega$ kills $H$ (`full_eq`); the zero branch is inherited from
`weightedOrbit`.

The factor $d=|\operatorname{chartDiscriminant}(\theta,p)|_F^{1/2}$ of the
statement equals `sqrtDiscriminant θ p` (`sqrt_chart`). At a twisted
semisimple point of a twist of finite geometric outer order,
`ArchOrbital.discriminant` (module `ArchOrbitalProof`) identifies the trailing
coefficient `chartDiscriminant θ p` of the shifted characteristic polynomial
with the nonzero moving determinant of the differential, and
`sqrtDiscriminant θ p` is by definition the square root of the
residue-normalized absolute value of that determinant.

## Component count and the full quotient

`schemeCentralizer` identifies the rational component quotient
`IdentityComponent.RationalComponentQuotient S.Z` with $H\backslash Z$, which
gives $k=[Z:H]$ through `Nat.card_congr`. Given `Components`, the projection
formula `IsCompatible.map_leftQuotientProjection` gives $r_*\nu_H=k\nu_Z$
because the intermediate quotient carries counting measure of total mass $k$
(`projection_count`). This quotient contains the coset of the identity, so its
finite cardinality is positive and $k\ne 0$. If $\omega$ kills $Z$, the
integrand on $H\backslash G(F)$ is the pullback along $r$ of the integrand on
$Z\backslash G(F)$, and dividing by $k$ removes the measure scalar
(`divide_projection`, `orbit_index`).

## Vanishing off the kernel

`orbit_zero` proves the vanishing in the remark on p. 34 of
Mœglin–Waldspurger without a commutation assumption between $H$ and $Z$.
Suppose $Z$ is not contained in the kernel of $\omega$. If $\omega$ does not
kill $H$, the integrand itself is zero. If it does, and the neutral integrand
is integrable, `IsCompatible.integral_in_stages` computes its integral by
first integrating over $H\backslash Z$ with counting measure. Right
translation by $z\in Z$ preserves the counting measure and multiplies the
inner integrand by $\omega(z)$, so a nonzero inner integral would force
$\omega(z)=1$ for every $z\in Z$; hence every inner integral, and so the total
integral, is zero. A nonintegrable integrand has Bochner integral zero by
definition. With trivial character the full quotient integral is
`TraceFormula.twistedOrbitalIntegral` after unfolding `weightedOrbit`.

## Regular transfer source

For a regular transfer source the identity $J=$ `Source.normalized` is
`full_eq` itself, and the comparison with `Source.fullIntegral` is
`Source.inv_index_mul_normalized` applied to `centralizerIndex`. The latter
requires each member of $Z$ to commute with each member of $H$, which
`RegularModel.commute` supplies from the commutative full centralizer. The
argument for general semisimple points above does not use this property.

## Identity twist

The identity automorphism has outer order one (`id_outer`). By
`Lie.targetMapLinear_innerIso` its differential at $x$ is the adjoint action of
$x$ on the Lie algebra, so `chartDiscriminant (Iso.refl G) x` is the trailing
coefficient of the characteristic polynomial of $\operatorname{Ad}(x)-1$,
which is `weylDiscriminant hG x` by definition (`chart_refl`). On points the
identity twist is the identity homomorphism, so with the trivial character the
integrand is the pullback of $f(x^{-1}px)$ along the projection to the quotient
by the ordinary centralizer. The integral map formula then gives
`TraceFormula.orbitalIntegral` for $r_*\nu_H$ (`raw_projection`), and
`divide_projection` gives the inverse-index comparison for $\nu_Z$.

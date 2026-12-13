# Recovering the scalar power relation from a character lift

This is a consequence of the character identity in Zou, *Local metaplectic
correspondence and applications* (2023), §3.1, (3.2). It addresses the
central character compatibility discussed in Remark 3.1. The proof uses
one nonzero value of the genuine character and does not require either
representation to be essentially square-integrable.

## Scalar translation

Write $S(x)$ for the twisted star map, $s(z^n)$ for the lift of the scalar
$z^n$ by the section and $z x$ for scalar multiplication. The predicate
`KPRegularStarScalarLaw` asserts

$$S(z x)=s(z^n) S(x)$$

whenever $x^n$ is regular semisimple. `kpRegularStarScalarLaw` proves it for
the two choices of Hilbert pairing in characteristic zero under the diagonal
torus law. For odd degree the odd scalar formula applies directly. For even
degree the scalar identity for the star sign supplies the extra factor in
the even formula.

The lemma `kpStarCharacterTransform_scalar_mul` compares the transforms at
$x$ and $z x$. Scalar multiplication identifies the power fibres, preserves
the Weyl factors and leaves the star ratios unchanged since the common
multiplier $s(z^n)$ is central. If the linear values on the translated fibre
are multiplied by $u$, the transform is multiplied by $u$ as well. The proof
reindexes the finite-support sum by left multiplication on the ambient group.

## Central characters

Suppose the two scalar characters are $\omega$ and $\widetilde\omega$.
`IsKPCharacterLift.scalarPower_of_nonzero` evaluates the transformed
identity at a star with nonzero character value $a$. The linear character
on the translated fibre is multiplied by $\omega(z)$. The genuine character
on the translated star is multiplied by $\widetilde\omega(s(z^n))$. Uniqueness
of character values and cancellation of $a$ give

$$\widetilde\omega(s(z^n))=\omega(z).$$

`IsKPCharacterLift.scalarPower_of_support` specializes to the twisted
Steinberg cover. It invokes the diagonal law for that cover and
[`hasNonzeroKPStarValue_of_support`](KPStarCharacterNonvanishing.md).
The hypotheses `KPGoodRegularSupportStatement` and
`KPCharacterLocalIntegrabilityStatement` remain explicit in this corollary.

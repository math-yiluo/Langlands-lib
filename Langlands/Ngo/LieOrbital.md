# The stable orbital integral of the integral Lie test

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Definition 1.7.1
and Theorem 1.12.7, uses the stable sum with trivial character and the
characteristic function of the integral Lie algebra. `stableLieIntegral`
constructs this sum for a rational Lie section \(x\) with an identified
commutative stabilizer \(J\).

Let \(G\) be an affine group of finite type over a nonarchimedean local
field \(k\), equipped with an integral model \(M\). Choose relative Lie
schemes `V` and `W` for the model and its generic group. Let \(L/k\) be
a Galois extension with a Hausdorff ring topology inducing the given
topology of \(k\). The intended geometric orbit uses a separable closure.
The construction uses the orbit over the specified \(L\).

`lieUnitSet` consists of the extensions to \(L\) of the
[integral Lie sections](../GroupScheme/IntegralModel/LieSections.md).
The map from the spectrum of the extension is an epimorphism, so
membership of an extended rational section is equivalent to integrality
of that section. Thus `lieUnitTest_apply` recovers the rational
characteristic function. For `lieUnitTest_act`, write a fixed integral
group element as the extension of a rational integral point. Naturality
and equivariance of restriction preserve the support, and the same
argument for the inverse proves invariance of the function.

In the fixed subgroup of \(G(L)\), `lieIntegralSubgroup` is compact
open. `lieGroupHaar` is the [left Haar measure](../GroupScheme/IntegralModel/FixedHaar.md)
uniquely giving this subgroup mass one. `lieGroupHaar_right` proves
right invariance for connected reductive \(G\). The composite of the
inverse rational fixed-point homeomorphism and the affine point
comparison identifies the fixed group with the group of affine
\(k\)-points. The determinant character of the adjoint representation
vanishes by the central and derived product theorem. Thus
`affinePoints_modularCharacter_eq_one` gives a trivial modular character,
which transports through the composite. The fixed group inherits local
compactness and second countability from the rational points, so this
triviality gives right invariance.

For the general integral assume right invariance of `lieGroupHaar`.
Given an affine commutative group \(J\) of finite type, an isomorphism
to the scheme stabilizer of \(x\), a Haar measure on \(J(k)\), and
finiteness of the rational classes in the orbit, `stableLieIntegral`
evaluates the [normalized scheme integral](../Endoscopy/StableOrbit/SchemeFamily.md)
on `unitTest (lieUnitSet M V W L)`. The sum uses the adjoint action and
the inverse in the argument of the test on each stabilizer quotient.

`stableLieIntegral_eq` proves equality with the stable sum for any
orbital family normalized by the same two measures and stabilizer map.
To apply orbital independence, `GaloisPoint.conjugate_isLocallyConstant`
chooses a finite intermediate field fixing the coordinates of a given
coefficient point using `exists_finite_fixing_algHoms`. The orbit map
is constant on the translates of its open fixing subgroup. With this
local constancy, `orbitalTransport` and `stableSectionIntegral_eq` give
the comparison. The construction does not establish convergence of the
individual orbital integrals or the finiteness of the class set.

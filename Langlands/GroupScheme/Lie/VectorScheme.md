# The affine Lie scheme

Let `G` be an affine group scheme over the spectrum of a commutative ring `R`.
Write `C = identityCotangent G` for the pullback of relative differentials to
the identity. The algebra `functionAlgebra G` is `SymmetricAlgebra R C`.
Its relative spectrum `vectorScheme G` lies in `Over (Spec R)`.
This definition also applies to nonsmooth groups. It does not require `C`
to be free, finite or projective.

For any commutative `R`-algebra `A`, a point of `G` over the dual numbers
of `A` reducing to the identity gives a derivation at the identity with values
in `A`. The linear equivalence `kernelFunctional G A` composes
`kernelDerivationLinearEquiv` with the inverse of `identityCotangentHomEquiv`.
The resulting functional sends the cotangent class of a differential `db` to
the coefficient of ε in the point's value on `b`. The source carries the
module structure on `Additive (lieKernel G A)` from multiplication in the
kernel and scaling of ε. The target is the module of `R`-linear maps `C → A`.

`evaluation G A` extends this functional to an algebra map by the universal
property of the symmetric algebra. Full faithfulness of `algSpec` gives the
equivalence `vectorPoints G A` from the kernel to actual scheme points.
`VectorPointsStatement` asks for affineness of the structure morphism, the
spectrum formula, evaluation on linear generators, its scaling formula for
every scalar in `A`, and naturality of both kinds of evaluation for every
`R`-algebra homomorphism. The statement is formulated here without its proof.

## Mathematical origin

Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math.
IHÉS 111 (2010), §1.1, pp. 8–9, uses the affine Lie space, its algebra of
regular functions and scalar dilations for a split reductive group over a
field. See also §1.3.3, p. 11, for the Lie scheme of a twisted group, and
§2.1, p. 29, for the adjoint stabilizers. The source is
`ngo-2010-fundamental-lemma-published`, `Published - IHES 111 (2010).pdf`,
SHA-256 `63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.
The arbitrary-ring formulation is an internal derivation from the Library's
`Lie.AffineCoordinates` and `Lie.SmoothScalarExtension` and the two universal
properties above. It makes no assertion about invariant rings.

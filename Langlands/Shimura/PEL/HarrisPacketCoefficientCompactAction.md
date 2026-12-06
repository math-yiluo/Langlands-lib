# The distinguished compact action on the Harris coefficient

The split complex similitude chart records a general linear matrix at
each real place and a common multiplier. The other matrix at each
place is determined by the inverse of the first, the signature
transpose, and the multiplier. This module composes the chart with
the scalar-extension tower equivalence to use the point group of the
coefficient representation.

`harrisPacketCoefficientGLFactor` inserts a matrix unit at the
distinguished place, identity matrices elsewhere, and multiplier one.
The formula for the first and second matrices and the homomorphism
property give continuity of the forward and inverse unit coordinates.

Restricting the algebraic coefficient action to the ordinary unitary
group inside this factor gives `harrisPacketCoefficientCompactAction`.
The algebraic orbit continuity theorem then gives continuous orbit
maps for the module topology. This compact real form of the
distinguished complex factor is the one used for the finite-dimensional
Hermitian form in the unitary-trick argument.

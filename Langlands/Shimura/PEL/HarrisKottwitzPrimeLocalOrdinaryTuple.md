# Harris tuples from ordinary polarized moduli

`Dat.tupleOfOrdinary` turns an ordinary polarized datum of relative dimension
\([E:\mathbb Q]n^2\) and degree \(d^2\), with \(d\) coprime to \(p\), into a
Harris tuple over the same locally Noetherian base. It uses the actual
integer-order action and its localized Rosati and determinant equations.
The constant-degree kernel criterion gives a prime-to-\(p\) polarization.

On locally Noetherian schemes, actual pullback preserves compatibility of
the integer-order action and commutes with `tupleOfOrdinary`. The canonical
dual comparison commutes with localization of the polarization, and the
localization of the endomorphism action commutes with base change.

An actual polarized equivariant isomorphism localizes to a Harris
isomorphism of scalar one by `primeToPIsoOfOrdinary`. The intertwining
equations extend from the integer order by linearity. In the converse
direction `tupleOfOrdinary_intertwines` uses injectivity of localization on
actual homomorphisms. `tupleOfOrdinary_polarization_eq` transports the target
polarization by the actual isomorphism and uses equality of the positive
degrees to identify the transported polarization with the source
polarization. This comparison applies at any specified algebraically closed
field-valued point.

These conversions are used in the fixed-degree moduli comparison of
K.-W. Lan, *Arithmetic compactifications of PEL-type Shimura varieties*,
Ph.D. thesis, Harvard University, 2008, Proposition 1.4.3.3.

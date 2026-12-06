# The Lie action on the matrix multiplicity space

Kottwitz identifies the multiplier-one real group with a product of signature
unitary groups, and uses the central and infinitesimal characters of the
contragredient coefficient to specify the discrete-series packet of the full
similitude group \(G(\mathbb R)\). The product is in Section 1, printed p. 655,
and the packet condition is on p. 657 of *On the λ-adic representations
associated to some simple Shimura varieties* (1992). The comparison below is
derived from the signature product and the coordinate construction of
`IsotypicMultiplicityFiniteVectors`.

`harrisMatrixMultiplicityLie` acts on the compact-finite vectors of the
multiplicity space of a matrix type of the compact complement. An element of the
distinguished Lie algebra acts in each coordinate via its inclusion in the
full Lie algebra. The coordinate maps land in the full compact-finite space.
The included Lie algebra commutes with the compact complement in the adjoint
action, since the complement is the identity at the distinguished place and the
included Lie elements vanish elsewhere. The full Harish-Chandra pair covariance
therefore gives the commutation needed by `multiplicityLieAction`.

`HarrisMatrixMultiplicityLieStatement` says that this action and the compact
action form a Harish-Chandra pair module at the distinguished place. It also
identifies the Hilbert-space derivative at zero along each real-form
exponential with the multiplicity Lie action.

The proof uses the injective map from the compact-finite multiplicity vectors
to the finite product of the full compact-finite spaces given by their
coordinates. A linear left inverse extends each algebraic linear functional to
that product, where it is a finite sum of coordinate functionals. Continuity and
weak differentiation then follow from the corresponding full compact-action
properties. The distinguished compact inclusion transfers tangent curves by
inserting identity matrices at the other places. Adjoint covariance is checked
on each coordinate using compatibility of the inclusion with conjugation.

For the Hilbert-space derivative, the inclusion sends a distinguished
real-form exponential to the full exponential of the included Lie element.
The full representation differentiates along this exponential, and
`hasDerivAt_multiplicityAction` transfers its derivative to the multiplicity
space.

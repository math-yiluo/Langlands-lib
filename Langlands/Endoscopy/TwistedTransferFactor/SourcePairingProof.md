# Proof of the rational source pairing formula

The geometric datum provides the [torus correspondence](../TransferFactor/ToralRelativeStatements.md). In `Tested.evaluate`, the test provides a torus with a proof of `IsTorus`, so uniqueness of the character from torus presentations applies to the chosen z-extension.

`sourcePairing` proves [SourcePairingStatement](SourcePairing.md). The characterization of the two characters in `geometricDatum` produces a representative of the endoscopic cocycle. Injectivity of the centre chart identifies any such representative with `aPrime`. The chart embedding reflects continuity. Evaluation at each cocharacter now gives the continuity required by `sourceParameter`.

For fixed $q$, two source invariants differ by a boundary by `sourceInvariant`. Descent of the pairing in its first variable gives equality of values against the cycle $\kappa$.

For the rational calculation, `Tested.evaluate` lifts a point to the z-extension by surjectivity on rational points. The torus presentation in the test and the defining presentation of the descended character give the same character upstairs by `via_unique`. Take the geometric cycle supplied by the test for the lift. Adjointness on the group side transfers the parameter to the common complex. Descent in the second variable then permits replacing it by the pullback of the torus parameter. Adjointness on the torus side and the classical torus evaluation finish the comparison.

Apply this calculation to $h^{-1}$. Projecting its abelianization representative gives a source invariant for $h^{-1}p\alpha(h)$. Move the projection across the pairing and remove the explicit boundary from the pullback of $\kappa$ using `sourceParameter`. The result is $\omega'(h^{-1})$. Inverting this value gives $\omega'(h)$ and leaving it unchanged gives $\omega_D(h)$.

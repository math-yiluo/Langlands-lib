# Lattice reduction of the Harris fixed-point coefficient operator

`PointCountHeckeCoefficients.fixedPointLatticeTransport` composes the lattice action of an element \(u\) of the tame level with the scaled Hecke transporter \(g\), in that order. On the ambient representation the composite is the action of \(gu\) in the opposite-group convention, multiplied by the power of the coefficient prime in the integral correspondence.

`PointCountHeckeCoefficients.fixedPointLiftEvaluation` first identifies the local sections in the fixed-point sum with sections on the trait model. It then evaluates in the first-leg frame of a lift to the common Hecke refinement and uses the reduction isomorphism of the coefficient module.

`PointCountHeckeCoefficients.fixedPointLiftEvaluation_intertwines` assumes a deck relation at the given reduction stage. Applying the deck operator for \(u\) to the Frobenius precomposition of the first frame gives the second frame. The trait operator factors as Frobenius pullback followed by the Hecke coefficient map. Evaluation converts these maps into the deck operator and the scaled transport on the stage module. The reduction isomorphism identifies their composition with the reduction of `fixedPointLatticeTransport`.
